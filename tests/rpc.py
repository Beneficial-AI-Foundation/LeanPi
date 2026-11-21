"""Exercise LeanPi's JSONL modes. --oracle also compares with installed Pi under a network sandbox."""

from contextlib import contextmanager
import http.server
import json
import os
from pathlib import Path
import runpy
import select
import signal
import subprocess
import sys
import tempfile
import threading


ROOT = Path(__file__).resolve().parents[1]
MOCK = runpy.run_path(str(ROOT / "tests/mock.py"))["Mock"]
LEAN = [str(ROOT / ".lake/build/bin/leanpi")]
PI = Path.home() / ".local/bin/pi"
MODEL = ["--model", "local-compat/wire-fixture"]
PROMPT = "check compatibility"
IGNORED = {"id", "timestamp", "durationMs", "toolCallId", "responseId", "sessionFile", "sessionId"}


@contextmanager
def fixture():
    with tempfile.TemporaryDirectory(prefix="leanpi-rpc-") as temporary:
        root = Path(temporary).resolve()
        agent, home, project = (root / name for name in ("agent", "home", "project"))
        for directory in (agent, home, project):
            directory.mkdir()
        (project / "demo.txt").write_text("after\n")
        (agent / "SYSTEM.md").write_text("Use the local fixture to answer the test.")
        with http.server.ThreadingHTTPServer(("127.0.0.1", 0), MOCK) as server:
            threading.Thread(target=server.serve_forever, daemon=True).start()
            port = server.server_port
            provider = {
                "baseUrl": f"http://127.0.0.1:{port}",
                "api": "openai-completions",
                "apiKey": "leanpi-fixture-key",
                "models": [{"id": "wire-fixture", "input": ["text", "image"]}],
            }
            (agent / "models.json").write_text(json.dumps({"providers": {"local-compat": provider}}))
            (agent / "settings.json").write_text('{"retry":{"baseDelayMs":80}}')
            canary = home / ".pi" / "agent" / "models.json"
            canary.parent.mkdir(parents=True)
            canary.write_text(json.dumps({"providers": {"wrong-agent-dir": provider}}))
            before = (canary.read_bytes(), canary.stat().st_mtime_ns)
            env = {
                "PATH": os.environ["PATH"],
                "HOME": str(home),
                "XDG_CONFIG_HOME": str(home / ".config"),
                "XDG_CACHE_HOME": str(home / ".cache"),
                "PI_CODING_AGENT_DIR": str(agent),
                "PI_OFFLINE": "1",
                "NO_PROXY": "127.0.0.1",
            }
            try:
                yield root, project, env, port
            finally:
                server.shutdown()
                assert (canary.read_bytes(), canary.stat().st_mtime_ns) == before
                assert list(canary.parent.iterdir()) == [canary]


def records(data):
    return [json.loads(line) for line in data.split(b"\n") if line]


def one_shot(cli, cwd, env, *args):
    out = subprocess.run([*cli, "--mode", "json", *MODEL, *args], cwd=cwd, env=env,
                         capture_output=True, timeout=15)
    assert out.returncode == 0 and not out.stderr, out.stderr.decode()
    return records(out.stdout)


class Rpc:
    @contextmanager
    def open(self, cli, cwd, env, *args, exit_code=0):
        self.child = subprocess.Popen([*cli, "--mode", "rpc", *MODEL, *args], cwd=cwd, env=env,
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                      bufsize=0)
        try:
            self.buffer = b""
            self.id = 0
            yield self
            self.child.stdin.close()
            assert self.child.wait(5) == exit_code
            assert not self.child.stderr.read()
        finally:
            if self.child.poll() is None:
                self.child.kill()
                self.child.wait()
            for stream in (self.child.stdin, self.child.stdout, self.child.stderr):
                stream.close()

    def send(self, kind, *, crlf=False, **fields):
        self.id += 1
        self.write(json.dumps({"type": kind, "id": str(self.id), **fields},
                              ensure_ascii=False).encode() + (b"\r\n" if crlf else b"\n"))
        return str(self.id)

    def write(self, value):
        self.child.stdin.write(value)

    def read(self):
        while b"\n" not in self.buffer:
            ready, _, _ = select.select([self.child.stdout], [], [], 12)
            assert ready, "RPC timed out waiting for an event"
            chunk = os.read(self.child.stdout.fileno(), 65536)
            assert chunk, "RPC closed stdout"
            self.buffer += chunk
        record, self.buffer = self.buffer.split(b"\n", 1)
        return json.loads(record)

    def until(self, test):
        result = [self.read()]
        while not test(result[-1]):
            result.append(self.read())
        return result

    def response_record(self, request, *, success=True):
        response = self.until(lambda event: event.get("type") == "response" and event.get("id") == request)[-1]
        assert response["success"] == success, response
        return response

    def response(self, request, *, success=True):
        return self.response_record(request, success=success).get("data")

    def call(self, kind, *, success=True, **fields):
        return self.response(self.send(kind, **fields), success=success)


def check_tool_run(events):
    types = [e["type"] for e in events]
    assert [t for t in types if t.startswith("tool_execution_")] == ["tool_execution_start", "tool_execution_end"]
    tool = next(e for e in events if e["type"] == "tool_execution_end")
    assert tool["toolName"] == "read" and not tool["isError"]
    assert tool["result"]["content"] == [{"type": "text", "text": "after\n"}]
    assert events[-1] == {"type": "agent_settled", "aborted": False}
    assert all("message" not in e and "partial" not in e["assistantMessageEvent"]
               for e in events if e["type"] == "message_update")
    start = next(e["assistantMessageEvent"] for e in events
                 if e.get("assistantMessageEvent", {}).get("type") == "toolcall_start")
    assert start["toolName"] == "read" and start["id"] == tool["toolCallId"], start


def tool_rpc(cli, cwd, env, *args):
    with Rpc().open(cli, cwd, env, *args) as rpc:
        models = rpc.response_record(rpc.send("get_available_models"))
        assert [m["provider"] for m in models["data"]["models"]] == ["local-compat"], "Agent directory canary failed"
        state = rpc.response_record(rpc.send("get_state"))
        request = rpc.send("prompt", message=PROMPT)
        events = rpc.until(lambda e: e["type"] == "agent_settled")
        assert events[0] == {"command": "prompt", "data": {"disposition": "started"},
                             "id": request, "success": True, "type": "response"}
        check_tool_run(events)
        requests = [rpc.send(k) for k in ("get_messages", "get_last_assistant_text", "get_session_stats", "get_state")]
        responses = [rpc.response_record(request) for request in requests]
        assert responses[1]["data"] == {"text": "Compatibility passed"}
        return [models, state, *events, *responses], state["data"].get("sessionFile")


def check_rpc_commands(root, project, env):
    session_dir = root / "rpc-sessions"
    agent_settings = Path(env["PI_CODING_AGENT_DIR"]) / "settings.json"
    settings = json.loads(agent_settings.read_text()) if agent_settings.exists() else {}
    agent_settings.write_text(json.dumps({**settings, "shellCommandPrefix": "export LEANPI_RPC_PREFIX=prefixed"}))
    with Rpc().open(LEAN, project, env, "--session-dir", str(session_dir), "--name", "Startup name") as rpc:
        initial = rpc.call("get_state")
        assert initial["sessionName"] == "Startup name" and Path(initial["sessionFile"]).parent == session_dir
        rpc.write(b"{\r\n")
        assert rpc.read()["command"] == "parse"
        rpc.write(b'{"type":"extension_ui_response","id":"ignored"}\n')
        assert rpc.call("nonexistent", success=False) is None
        assert rpc.call("get_entries", success=False, since="bad") is None
        assert rpc.call("set_model", success=False, provider="missing", modelId="missing") is None
        assert rpc.call("cycle_model") is None
        assert rpc.call("set_model", provider="local-compat", modelId="wire-fixture")["id"] == "wire-fixture"
        assert rpc.call("get_available_thinking_levels") == {"levels": ["off"]}
        assert rpc.call("cycle_thinking_level") is None
        rpc.call("set_thinking_level", level="high")
        rpc.call("set_steering_mode", mode="all")
        rpc.call("set_follow_up_mode", mode="all")
        rpc.call("set_auto_compaction", enabled=False)
        assert rpc.call("get_state")["autoCompactionEnabled"] is False
        rpc.call("set_auto_retry", enabled=True)
        rpc.call("abort_retry")
        assert rpc.call("get_commands") == {"commands": []}
        rpc.call("compact", success=False)
        name = "A\u2028B\u2029C"
        assert rpc.response(rpc.send("set_session_name", crlf=True, name=name)) is None
        state = rpc.call("get_state")
        assert state["sessionName"] == name and state["steeringMode"] == state["followUpMode"] == "all"
        assert rpc.call("steer", message="queued") == {"disposition": "queued"}
        assert rpc.call("follow_up", message="next") == {"disposition": "queued"}
        assert rpc.call("clear_queue") == {"steering": ["queued"], "followUp": ["next"]}

        bash = rpc.send("bash", command="printf 'from bash\\n'; exit 3", excludeFromContext=True)
        events = rpc.until(lambda e: e.get("type") == "response" and e.get("id") == bash)
        assert events[0] == {"type": "bash_execution_update", "id": bash, "delta": "from bash\n"}
        assert events[-1]["data"] == {"output": "from bash\n", "cancelled": False, "truncated": False, "exitCode": 3}
        assert rpc.call("bash", command='printf "%s" "$LEANPI_RPC_PREFIX"')["output"] == "prefixed"
        cancelled_bash = rpc.send("bash", command="printf 'started\\n'; sleep 4")
        rpc.until(lambda e: e.get("id") == cancelled_bash and e["type"] == "bash_execution_update")
        abort = rpc.send("abort_bash")
        events = rpc.until(lambda e: e.get("id") == cancelled_bash and e["type"] == "response")
        assert events[-1]["data"]["cancelled"] is True
        if not any(e.get("id") == abort for e in events):
            rpc.response(abort)

        prompt = rpc.send("prompt", message="retry fixture")
        rpc.response(prompt)
        events = rpc.until(lambda e: e["type"] == "agent_settled")
        assert any(e["type"] == "agent_end" and e["willRetry"] for e in events)
        assert any(e["type"] == "auto_retry_end" and e["success"] for e in events)
        prompt = rpc.send("prompt", message="slow fixture")
        rpc.response(prompt)
        rejected = rpc.send("prompt", message="busy")
        assert rpc.response(rejected, success=False) is None
        assert rpc.call("prompt", message="queued follow-up", streamingBehavior="followUp") == {"disposition": "queued"}
        rpc.call("abort")
        assert rpc.call("get_last_assistant_text") == {"text": "Finished fixture"}
        image = {"type": "image", "data": "ZmFrZQ==", "mimeType": "image/png"}
        rpc.response(rpc.send("prompt", message="image fixture", images=[image]))
        rpc.until(lambda e: e["type"] == "agent_settled")
        assert any(isinstance(m["content"], list) and image in m["content"]
                   for m in rpc.call("get_messages")["messages"] if m["role"] == "user")
        fork = rpc.call("get_fork_messages")
        assert fork["messages"][0]["text"] == "retry fixture"
        leaf = rpc.call("get_entries")["leafId"]
        assert rpc.call("get_entries", since=leaf) == {"entries": [], "leafId": leaf}
        assert rpc.call("get_tree")["leafId"] == leaf
        exported = Path(rpc.call("export_html", outputPath=str(root / "test.html"))["path"])
        assert "retry fixture" in exported.read_text()
        compact = rpc.send("compact", customInstructions="retry summaries")
        events = rpc.until(lambda e: e.get("id") == compact and e["type"] == "response")
        assert [e["type"] for e in events] == [
            "compaction_start", "summarization_retry_scheduled", "summarization_retry_attempt_start",
            "summarization_retry_finished", "compaction_end", "response",
        ], events
        result = events[-1]["data"]
        assert "fixture summary" in result["summary"] and result["estimatedTokensAfter"] > 0, result
        assert rpc.call("clone") == {"cancelled": False}
        assert rpc.call("fork", entryId=fork["messages"][0]["entryId"]) == {"text": "retry fixture", "cancelled": False}
        assert rpc.call("new_session", parentSession=state["sessionFile"]) == {"cancelled": False}
        child_file = Path(rpc.call("get_state")["sessionFile"])
        assert child_file.parent == session_dir
        assert not child_file.exists()  # Like Pi, a new session file appears with its first message.
        rpc.response(rpc.send("prompt", message="retry fixture"))
        rpc.until(lambda e: e["type"] == "agent_settled")
        assert records(child_file.read_bytes())[0]["parentSession"] == state["sessionFile"]
        assert rpc.call("switch_session", sessionPath=state["sessionFile"]) == {"cancelled": False}
        assert rpc.call("get_state")["sessionName"] == name
    with Rpc().open(LEAN, project, env, "--no-session") as rpc:
        state = rpc.call("get_state")
        assert state["steeringMode"] == state["followUpMode"] == "all" and not state["autoCompactionEnabled"]


def check_resources(project, env):
    agent = Path(env["PI_CODING_AGENT_DIR"])
    prompt = agent / "prompts" / "inspect.md"
    prompt.parent.mkdir()
    prompt.write_text("---\ndescription: Inspect a fixture\n---\nInspect $1")
    skill = agent / "skills" / "verify" / "SKILL.md"
    skill.parent.mkdir(parents=True)
    skill.write_text("---\nname: verify\ndescription: Verify the fixture\n---\nCheck the fixture.")
    with Rpc().open(LEAN, project, env, "--no-session") as rpc:
        commands = rpc.call("get_commands")["commands"]
        for command, name, kind, path in zip(commands, ("inspect", "skill:verify"),
                                              ("prompt", "skill"), (prompt, skill)):
            assert command["name"] == name and command["source"] == kind
            assert command["sourceInfo"] == {"source": "auto", "scope": "user",
                                              "origin": "top-level", "path": str(path)}
        assert len(commands) == 2
        rpc.call("follow_up", message="/skill:verify")
        assert "<skill" in rpc.call("clear_queue")["followUp"][0]
        rpc.call("prompt", message="/inspect value")
        rpc.until(lambda event: event["type"] == "agent_settled")
        messages = rpc.call("get_messages")["messages"]
        assert any(m["role"] == "user" and m["content"][0]["text"] == "Inspect value" for m in messages)
    events = one_shot(LEAN, project, env, "--no-session", "/inspect value")
    assert any(e.get("message", {}).get("role") == "user" and e["message"]["content"][0]["text"] == "Inspect value"
               for e in events)


def check_shutdown(project, env):
    with Rpc().open(LEAN, project, env, "--no-session", exit_code=143) as rpc:
        rpc.call("prompt", message="slow fixture")
        rpc.child.send_signal(signal.SIGTERM)
        assert rpc.child.wait(5) == 143
    with Rpc().open(LEAN, project, env, "--no-session", exit_code=129) as rpc:
        rpc.call("get_state")
        rpc.child.send_signal(signal.SIGHUP)
        assert rpc.child.wait(5) == 129


def normal(value):
    if isinstance(value, list):
        return [normal(v) for v in value]
    if isinstance(value, dict):
        return {key: normal(val) for key, val in sorted(value.items()) if key not in IGNORED}
    return value


def differences(left, right, path):
    if left == right:
        return
    if isinstance(left, list) and isinstance(right, list):
        if len(left) != len(right):
            yield f"{path} length: {len(left)} → {len(right)}"
        for index, (a, b) in enumerate(zip(left, right)):
            yield from differences(a, b, f"{path}[{index}]")
    elif isinstance(left, dict) and isinstance(right, dict):
        for key in sorted(left.keys() | right.keys()):
            yield from differences(left.get(key, "<absent>"), right.get(key, "<absent>"), f"{path}.{key}")
    else:
        yield f"{path}: {left!r} → {right!r}"


def diff(label, pi, lean):
    delta = list(differences(normal(pi), normal(lean), "$"))
    print(f"{label}: {len(pi)} Pi records, {len(lean)} LeanPi records")
    print("\n".join(delta) if delta else "Parsed diff is empty.")
    return not delta


def oracle(project, env, port):
    # Fail closed before launching Pi when the seatbelt profile cannot be applied.
    # Its process and descendants cannot contact any other network destination or read real Pi config.
    real_agent = str(Path.home() / ".pi" / "agent")
    profile = (f'(version 1)(allow default)(deny network*)'
               f'(allow network-outbound (remote ip "localhost:{port}"))'
               f'(deny file-read* file-write* (subpath {json.dumps(real_agent)}))')
    pi = ["/usr/bin/sandbox-exec", "-p", profile, str(PI), "--offline",
          "--no-extensions", "--no-skills", "--no-prompt-templates", "--no-themes"]
    subprocess.run([*pi[:3], "/usr/bin/true"], check=True, capture_output=True, env=env, cwd=project)
    json_match = diff("JSON events", one_shot(pi, project, env, "--no-session", PROMPT),
                      one_shot(LEAN, project, env, "--no-session", PROMPT))
    pi_rpc, pi_file = tool_rpc(pi, project, env)
    lean_rpc, lean_file = tool_rpc(LEAN, project, env)
    rpc_match = diff("RPC events and responses", pi_rpc, lean_rpc)
    for cli, name, foreign in ((pi, "Pi", lean_file), (LEAN, "LeanPi", pi_file)):
        events = one_shot(cli, project, env, "--session", foreign, f"resume with {name}")
        assert any(record.get("message", {}).get("role") == "assistant"
                   and record["message"]["content"] == [{"type": "text", "text": "Resumed fixture"}]
                   for record in events if record["type"] == "message_end")
        persisted = records(Path(foreign).read_bytes())
        assert events[0]["id"] == persisted[0]["id"]
        assert persisted[-1]["message"]["content"][0]["text"] == "Resumed fixture"
        print(f"{name} opened and appended to the foreign session; the mock verified replay of its read tool result.")
    print("Agent-directory canary passed. Pi ran with a fake HOME, explicit agent directory, offline flags, and loopback-only egress.")
    return json_match and rpc_match


if __name__ == "__main__":
    with fixture() as (root, project, env, port):
        if sys.argv[1:] == ["--oracle"]:
            assert oracle(project, env, port), "Parsed wire differences remain"
        else:
            events = one_shot(LEAN, project, env, "--no-session", PROMPT, "second prompt")
            assert events[0]["type"] == "session" and events[0]["version"] == 3
            end = next(i for i, event in enumerate(events) if event["type"] == "agent_settled")
            check_tool_run(events[1:end + 1])
            assert sum(e["type"] == "agent_settled" for e in events) == 2
            tool_rpc(LEAN, project, env, "--no-session")
            check_rpc_commands(root, project, env)
            check_resources(project, env)
            check_shutdown(project, env)
            print("JSON and RPC framing, tools, commands, resources, retries, compaction, sessions, and shutdown passed.")
