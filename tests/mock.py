"""Local HTTP fixtures and PTY checks for the compiled executables."""

import base64
from contextlib import contextmanager
import fcntl
import http.server
import json
import os
from pathlib import Path
import pty
import select
import signal
import struct
import subprocess
import tempfile
import termios
import threading
import time

BIN = Path(".lake/build/bin").resolve()
SSE = Path("tests/fixtures/codex.sse").read_bytes()
DELTA_END = SSE.index(b'\n\n', SSE.index(b'"delta":"Hi"')) + 2
CLAIM = {"https://api.openai.com/auth": {"chatgpt_account_id": "leanpi-test"}}
BEARER = "leanpi-test." + base64.urlsafe_b64encode(json.dumps(CLAIM).encode()).decode().rstrip("=") + ".invalid"


class Mock(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *args):
        pass

    def headers_for(self, status, size, content_type=None):
        self.send_response(status)
        self.send_header("Content-Length", str(size))
        self.send_header("Connection", "close")
        if content_type:
            self.send_header("Content-Type", content_type)
        self.end_headers()

    def do_PATCH(self):
        assert self.path == "/pull"
        assert self.headers["x-fixture"] == "yes"
        assert self.rfile.read(int(self.headers["content-length"])) == b"\0\x02\xff\n"
        self.send_response_only(103)
        self.send_header("x-early", "ignored")
        self.end_headers()
        body = (bytes(range(256)) * 313)[:80000]
        self.send_response(201)
        self.send_header("x-mock", "pull")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if self.path == "/stall":
            self.headers_for(200, 2)
            time.sleep(3)
        elif self.path == "/truncated":
            self.headers_for(200, 5)
            self.wfile.write(b"hi")
        else:
            self.headers_for(404, 0)

    def check_compatible_provider(self):
        anthropic = self.path == "/v1/messages"
        if anthropic:
            assert self.headers["x-api-key"] == "leanpi-fixture-key"
            assert self.headers["anthropic-version"] == "2023-06-01"
        else:
            assert self.headers["authorization"] == "Bearer leanpi-fixture-key"
        body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        assert body["model"] == "wire-fixture" and body["stream"]
        args = {"path": "demo.txt"}
        if anthropic:
            assert body["system"] and body["tools"][0]["input_schema"]["required"] == ["path"]
            messages = body["messages"]
            assert messages[0]["content"][0]["text"] == "check compatibility"
            events = [{"type": "message_start", "message": {
                "id": "message-fixture", "model": "wire-fixture", "usage": {"input_tokens": 5}
            }}]
            if len(messages) == 1:
                assert messages[0]["role"] == "user"
                events.extend([
                    {"type": "content_block_start", "index": 0,
                     "content_block": {"type": "tool_use", "id": "read-1", "name": "read", "input": {}}},
                    {"type": "content_block_delta", "index": 0,
                     "delta": {"type": "input_json_delta", "partial_json": json.dumps(args)}},
                ])
                reason = "tool_use"
            else:
                assert messages[1]["content"][0]["input"] == args
                assert messages[2]["content"][0] == {
                    "type": "tool_result", "tool_use_id": "read-1", "is_error": False,
                    "content": [{"type": "text", "text": "after\n"}],
                }
                events.extend([
                    {"type": "content_block_start", "index": 0, "content_block": {"type": "text", "text": ""}},
                    {"type": "content_block_delta", "index": 0,
                     "delta": {"type": "text_delta", "text": "Compatibility passed"}},
                ])
                reason = "end_turn"
            events += [
                {"type": "content_block_stop", "index": 0},
                {"type": "message_delta", "delta": {"stop_reason": reason}, "usage": {"output_tokens": 4}},
                {"type": "message_stop"},
            ]
        else:
            assert body["tools"][0]["function"]["parameters"]["required"] == ["path"]
            messages = body["messages"]
            assert messages[0]["role"] == "system" and messages[1]["content"] == "check compatibility"
            if len(messages) == 2:
                deltas = [{"tool_calls": [{"index": 0, "id": "read-1", "type": "function",
                                           "function": {"name": "read", "arguments": '{"path":'}}]},
                          {"tool_calls": [{"index": 0, "function": {"arguments": '"demo.txt"}'}}]}]
                reason = "tool_calls"
            else:
                assert json.loads(messages[2]["tool_calls"][0]["function"]["arguments"]) == args
                assert messages[3] == {"role": "tool", "tool_call_id": "read-1", "content": "after\n"}
                deltas = [{"content": "Compatibility passed"}]
                reason = "stop"
            events = [{"id": "completion-fixture", "choices": [{"index": 0, "delta": delta}]} for delta in deltas]
            events += [
                {"choices": [{"index": 0, "delta": {}, "finish_reason": reason}]},
                {"choices": [], "usage": {"prompt_tokens": 5, "completion_tokens": 4, "total_tokens": 9}},
            ]
        data = "".join("data: " + json.dumps(event) + "\n\n" for event in events).encode()
        if not anthropic:
            data += b"data: [DONE]\n\n"
        self.headers_for(200, len(data), "text/event-stream")
        self.wfile.write(data)

    def do_POST(self):
        if self.path in ("/v1/messages", "/chat/completions"):
            self.check_compatible_provider()
            return
        assert self.path == "/backend-api/codex/responses"
        assert self.headers.get("authorization") == "Bearer " + BEARER
        for name, value in {
            "chatgpt-account-id": "leanpi-test",
            "openai-beta": "responses=experimental",
            "originator": "pi",
            "user-agent": "pi",
            "content-type": "application/json",
            "accept": "text/event-stream",
        }.items():
            assert self.headers[name] == value, f"Unexpected {name} header"
        body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        assert body["instructions"].startswith("You are a coding assistant running inside pi") or (
            "Fixture system prompt" in body["instructions"]
        )
        assert body["store"] is False and body["stream"] is True
        prompts = [entry["content"][0]["text"] for entry in body["input"] if entry.get("role") == "user"]
        prompt = prompts[0]
        assert [tool["name"] for tool in body["tools"]] == ["read", "bash", "edit", "write"]
        if prompt == "run the tools":
            assert body["model"] == "fixture-model"
            outputs = [entry for entry in body["input"] if entry.get("type") == "function_call_output"]
            expected = [
                ("read", {"path": "demo.txt"}, "before\n"),
                ("edit", {"path": "demo.txt", "edits": [{"oldText": "before", "newText": "after"}]},
                 "Successfully replaced 1 block(s) in demo.txt."),
                ("bash", {"command": "cat demo.txt"}, "after\n"),
            ]
            for index, output in enumerate(outputs):
                name, args, text = expected[index]
                assert output == {"type": "function_call_output", "call_id": "call_" + name, "output": text}
                assert {"type": "function_call", "call_id": "call_" + name, "id": "fc_" + name,
                        "name": name, "arguments": json.dumps(args, separators=(",", ":"), sort_keys=True)} in body["input"]
            if len(outputs) < len(expected):
                name, args, _ = expected[len(outputs)]
                body = tool_sse(name, args)
            else:
                assert prompts == ["run the tools"] + ["verify history"] * (len(prompts) - 1)
                body = SSE.replace(b"! \xf0\x9f\x91\x8b", b" tools complete")
            self.headers_for(200, len(body), "text/event-stream")
            self.wfile.write(body)
            return
        assert body["model"] == "gpt-6.1-sol"
        if prompt == "fail":
            error = json.dumps({"error": {"message": BEARER}}).encode()
            self.headers_for(401, len(error))
            self.wfile.write(error)
            return
        self.headers_for(200, len(SSE), "text/event-stream")
        self.wfile.write(SSE[:DELTA_END])
        self.wfile.flush()
        if prompt == "cancel":
            time.sleep(8)
        else:
            self.wfile.write(SSE[DELTA_END:])


def tool_sse(name, arguments):
    item = {"type": "function_call", "name": name, "id": "fc_" + name, "call_id": "call_" + name}
    events = [
        {"type": "response.output_item.added", "output_index": 0,
         "item": {**item, "arguments": ""}},
        {"type": "response.function_call_arguments.delta", "output_index": 0,
         "delta": json.dumps(arguments)},
        {"type": "response.output_item.done", "output_index": 0,
         "item": {**item, "arguments": json.dumps(arguments)}},
        {"type": "response.completed", "response": {"status": "completed"}},
    ]
    return "".join("data: " + json.dumps(event) + "\n\n" for event in events).encode()


@contextmanager
def terminal(args, env):
    master, slave = pty.openpty()
    try:
        fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", 24, 80, 0, 0))
        saved = termios.tcgetattr(slave)
        with subprocess.Popen(args, stdin=slave, stdout=slave, stderr=slave, env=env) as child:
            try:
                yield child, master
                assert termios.tcgetattr(slave) == saved, f"Terminal settings were not restored: {saved!r} -> {termios.tcgetattr(slave)!r}"
            finally:
                if child.poll() is None:
                    child.kill()
    finally:
        os.close(master)
        os.close(slave)


def read_until(master, expected):
    until = time.monotonic() + 5
    output = b""
    while expected not in output:
        ready, _, _ = select.select([master], [], [], max(0, until - time.monotonic()))
        assert ready, "Timed out waiting for terminal output"
        output += os.read(master, 4096)


def run_mock():
    with tempfile.TemporaryDirectory(prefix="leanpi-test-") as directory:
        auth = Path(directory) / "auth.json"
        fixture = "\ufeff" + json.dumps({
            "leanpi-test": {
                "type": "oauth", "access": BEARER, "refresh": "fixture-refresh", "expires": 4102444800000
            },
            "fixture-api": {"type": "api_key", "key": "fixture-${PART}-$$-$!-$LEANPI_FIXTURE_VALUE", "env": {"PART": "test"}},
            "fixture-empty": {"type": "api_key"},
            "fixture-command": {"type": "api_key", "key": "!exit 1"},
        })
        auth.write_text(fixture, encoding="utf-8")
        initial_mtime = auth.stat().st_mtime_ns
        with http.server.ThreadingHTTPServer(("127.0.0.1", 0), Mock) as server:
            threading.Thread(target=server.serve_forever, daemon=True).start()
            port = str(server.server_port)
            env = {
                **os.environ,
                "PI_CODING_AGENT_DIR": directory,
                "LEANPI_TEST_PORT": port,
                "LEANPI_FIXTURE_VALUE": "value",
                "NO_PROXY": "127.0.0.1",
                "no_proxy": "127.0.0.1",
            }
            try:
                subprocess.run([BIN / "leanpi-tests", port], env=env, check=True, timeout=15)
                with terminal([BIN / "leanpi-tests", "terminal"], env) as (child, master):
                    read_until(master, b"terminal ready")
                    os.write(master, b"\x1b[A\x1b[B\x1b[C\x1b[D" + "é".encode() + b"\x03\x1b")
                    assert child.wait(5) == 0, "Terminal key, size or exception check failed"
                print("PTY keys, size, and restoration after an exception passed", flush=True)
                cli = [BIN / "leanpi", "-p"]
                out = subprocess.run([*cli, "--no-session", "say hi"], env=env, capture_output=True, timeout=5)
                assert out.returncode == 0 and out.stdout == "Hi! 👋\n".encode() and not out.stderr, (
                    f"Mock print mode failed with code {out.returncode}"
                )
                print('$ leanpi -p "say hi"  # local Codex mock')
                print(out.stdout.decode(), end="", flush=True)
                project = Path(directory).resolve() / "project"
                (project / ".pi").mkdir(parents=True)
                (project / "demo.txt").write_text("before\n")
                (project / ".pi" / "SYSTEM.md").write_text("Fixture system prompt\n")
                (project / ".pi" / "APPEND_SYSTEM.md").write_text("Fixture appendix\n")
                (project / "CLAUDE.md").write_text("Fixture project instructions\n")
                (project / ".pi" / "settings.json").write_text('{"defaultModel":"fixture-model"}')
                tool_result = subprocess.run(
                    [*cli, "run the tools"], cwd=project, env=env, capture_output=True, timeout=8,
                )
                assert tool_result.returncode == 0 and not tool_result.stderr, tool_result.stderr
                assert tool_result.stdout == b"Hi tools complete\n" and (project / "demo.txt").read_text() == "after\n"
                session_dir = Path(directory) / "sessions" / ("--" + str(project)[1:].replace("/", "-") + "--")
                (session_file,) = session_dir.glob("*.jsonl")
                entries = [json.loads(line) for line in session_file.read_text().splitlines()]
                assert entries[0]["version"] == 3 and entries[0]["cwd"] == str(project)
                assert all(entry["parentId"] == parent["id"] for parent, entry in zip(entries[1:], entries[2:]))
                assert entries[1]["modelId"] == "fixture-model"
                system = entries[2]["message"]
                assert "Fixture appendix" in system["sections"]["addendum"]
                assert "Fixture project instructions" in system["sections"]["project_context"]
                print('$ leanpi -p "run the tools"  # local Codex mock', flush=True)
                print(tool_result.stdout.decode(), end="", flush=True)
                for entry in entries[1:]:
                    msg = entry.get("message", {})
                    if msg.get("role") == "toolResult":
                        print(f'{msg["toolName"]} -> {msg["content"][0]["text"].rstrip()}', flush=True)
                subprocess.run([BIN / "leanpi-agent-tests", "parse", session_file], env=env, check=True, timeout=5)
                continued = subprocess.run(
                    [*cli, "-c", "verify history"], cwd=project, env=env, capture_output=True, timeout=8,
                )
                assert continued.returncode == 0 and continued.stdout == b"Hi tools complete\n", continued.stderr
                assert len(list(session_dir.glob("*.jsonl"))) == 1
                assert len(session_file.read_text().splitlines()) == len(entries) + 2
                print("Print-mode continue replayed history and appended to the same session", flush=True)
                resumed = subprocess.run(
                    [*cli, "-r", "verify history"], cwd=project, env=env, capture_output=True, timeout=8,
                )
                assert resumed.returncode == 0 and resumed.stdout == b"Hi tools complete\n", resumed.stderr
                assert len(session_file.read_text().splitlines()) == len(entries) + 4
                print("Noninteractive resume reopened the latest session", flush=True)
                for provider in ("anthropic", "openai"):
                    reply = subprocess.run(
                        [*cli, "--no-session", "--provider", provider, "--model", "wire-fixture",
                         "check compatibility"], cwd=project, env=env, capture_output=True, timeout=5,
                    )
                    assert reply.returncode == 0 and reply.stdout == b"Compatibility passed\n", reply.stderr
                    print(f"{provider} mock streamed a tool call and accepted its result", flush=True)
                assert len(list(session_dir.glob("*.jsonl"))) == 1
                fail = subprocess.run([*cli, "--no-session", "fail"], env=env, capture_output=True, timeout=5)
                assert fail.returncode == 1 and not fail.stdout and fail.stderr == b"Codex returned HTTP 401\n"
                for key in (b"\x03", b"\x1b", None):
                    with terminal([*cli, "--no-session", "cancel"], env) as (child, master):
                        read_until(master, b"Hi")
                        if key is None:
                            child.send_signal(signal.SIGINT)
                        else:
                            os.write(master, key)
                        read_until(master, b"Request aborted")
                        deadline = time.monotonic() + 3
                        while child.poll() is None and time.monotonic() < deadline:
                            ready, _, _ = select.select([master], [], [], 0.05)
                            if ready:
                                os.read(master, 4096)
                        assert child.poll() == 130, f"PTY cancellation failed for {key!r}"
                print("Ctrl-C, Escape, SIGINT, and terminal restoration passed", flush=True)
                assert auth.read_text(encoding="utf-8") == fixture and auth.stat().st_mtime_ns == initial_mtime
                print("HTTP errors redact remote bodies and fixture auth stayed read-only", flush=True)
            finally:
                server.shutdown()


def live_agent_dir(env):
    configured = env.get("LEANPI_LIVE_AGENT_DIR")
    if not configured:
        raise ValueError("Set LEANPI_LIVE_AGENT_DIR to a separately logged-in disposable agent directory.")
    home = Path(env["HOME"]) if env.get("HOME") else Path.home()
    default = (home / ".pi" / "agent").resolve()
    directory = Path(configured).expanduser().resolve()
    auth = directory / "auth.json"
    if not auth.is_file():
        raise ValueError("Log in separately to the disposable agent directory before live smoke testing.")
    default_auth = default / "auth.json"
    if (directory == default or auth.resolve().parent != directory
            or (default.exists() and os.path.samefile(directory, default))
            or (default_auth.exists() and os.path.samefile(auth, default_auth))):
        raise ValueError("Live smoke testing requires credentials inside a disposable agent directory.")
    return directory


def check_live_agent_guard():
    with tempfile.TemporaryDirectory(prefix="leanpi-live-guard-") as tmp:
        home = Path(tmp)
        default = home / ".pi" / "agent"
        default.mkdir(parents=True)
        (default / "auth.json").touch()
        alias = home / "alias"
        alias.symlink_to(default, target_is_directory=True)
        disposable = home / "disposable"
        disposable.mkdir()
        auth = disposable / "auth.json"
        auth.symlink_to(default / "auth.json")
        hard = home / "hard"
        hard.mkdir()
        os.link(default / "auth.json", hard / "auth.json")
        env = {"HOME": tmp}
        for directory in (None, default, alias, disposable, hard):
            if directory is not None:
                env["LEANPI_LIVE_AGENT_DIR"] = str(directory)
            try:
                live_agent_dir(env)
            except ValueError:
                pass
            else:
                raise AssertionError("Live smoke test accepted a missing or unsafe agent directory")
        auth.unlink()
        auth.touch()
        env["LEANPI_LIVE_AGENT_DIR"] = str(disposable)
        assert live_agent_dir(env) == disposable.resolve()
        # Reverse symlink: production auth.json points at the candidate file.
        (default / "auth.json").unlink()
        (default / "auth.json").symlink_to(auth)
        try:
            live_agent_dir(env)
        except ValueError:
            pass
        else:
            raise AssertionError("Live smoke test accepted the target of the production auth.json")
    print("Live smoke test requires an explicit disposable directory and rejects realpath aliases", flush=True)


if __name__ == "__main__":
    check_live_agent_guard()
    run_mock()
    if os.environ.get("LEANPI_LIVE") == "1":
        env = os.environ.copy()
        try:
            env["PI_CODING_AGENT_DIR"] = str(live_agent_dir(env))
        except ValueError as error:
            raise SystemExit(str(error)) from None
        env.pop("LEANPI_TEST_PORT", None)
        env.pop("LEANPI_TEST_OAUTH_PORT", None)
        out = subprocess.run(
            [BIN / "leanpi", "-p", "--no-session", "Reply with exactly LEANPI_OK"],
            env=env, capture_output=True, timeout=60,
        )
        assert out.returncode == 0 and out.stdout.strip() == b"LEANPI_OK", "Live smoke test failed"
        print("Live Codex smoke test passed with disposable credentials")
