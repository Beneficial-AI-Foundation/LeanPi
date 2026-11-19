"""Disposable filesystem, process, and local-provider regressions for the R1 review."""

import fcntl
import http.server
import json
import os
from pathlib import Path
import pty
import resource
import runpy
import select
import signal
import stat
import struct
import subprocess
import tempfile
import termios
import threading
import time

BIN = Path(".lake/build/bin").resolve()


def wait_for(predicate):
    deadline = time.monotonic() + 5
    while not predicate():
        assert time.monotonic() < deadline, "Timed out waiting for fixture"
        time.sleep(0.01)


def file_limit(size):
    def configure():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))

    return configure


def filesystem(project, env):
    def tool(name, *, limit=None, **args):
        return subprocess.run(
            [BIN / "leanpi-agent-tests", "tool", project, name, json.dumps(args)],
            cwd=project, env=env, capture_output=True, text=True, timeout=5,
            preexec_fn=file_limit(limit) if limit is not None else None,
        )

    target = project / "write-target"
    target.write_text("before")
    target.chmod(0o640)
    alias = project / "alias"
    alias.symlink_to(target.name)
    failed = tool("write", path=alias.name, content="x" * 4096, limit=256)
    assert failed.returncode != 0 and target.read_text() == "before", "S3 staged writes survive a short write"
    failed = tool("edit", path=alias.name, oldText="before", newText="x" * 4096, limit=256)
    assert failed.returncode != 0 and target.read_text() == "before", "S3 staged edits survive a short write"
    assert not list(project.glob(".leanpi-*")), "S3 staged writes survive a short write"
    assert tool("write", path=alias.name, content="after").returncode == 0
    assert alias.is_symlink() and target.read_text() == "after" and stat.S_IMODE(target.stat().st_mode) == 0o640
    dangling = project / "dangling"
    dangling.symlink_to("new-target")
    assert tool("write", path=dangling.name, content="created").returncode == 0
    assert dangling.is_symlink() and (project / "new-target").read_text() == "created"

    other = project.parent / "other"
    (other / "child").mkdir(parents=True)
    (other / "notes").write_text("outside")
    (project / "link").symlink_to(other / "child")
    (project / "notes").write_text("inside")
    assert tool("write", path="link/../notes", content="edited").returncode == 0
    assert (project / "notes").read_text() == "edited" and (other / "notes").read_text() == "outside", (
        "S4 lexically resolve before following symlinks"
    )

    for data, needle in [("aaaa", "aaa"), ("'answer'\n‘answer’", "'answer'"), ("ABC\nＡＢＣ", "ABC")]:
        target.write_text(data)
        rejected = tool("edit", path=target.name, oldText=needle, newText="changed")
        assert rejected.returncode != 0 and "must be unique" in rejected.stderr and target.read_text() == data, (
            "S15 overlapping and normalized edits conflict"
        )

    path = project / "wide; printf '$x'.txt"
    path.write_text("x" * 52000)
    notice = tool("read", path=path.name)
    assert notice.returncode == 0 and "exceeds 50.0KB limit" in notice.stdout
    assert "Use bash" not in notice.stdout and path.name not in notice.stdout, "S16 long-line notice omits shell syntax"

    result = tool("bash", command="(sleep 0.4; printf done > background) >/dev/null 2>&1 &")
    assert result.returncode == 0, "S8 successful shell preserves background work"
    background = project / "background"
    wait_for(lambda: background.exists() and background.read_text() == "done")

    header = {"type": "session", "version": 3, "id": "shared", "timestamp": "2026-01-01T00:00:00.000Z",
              "cwd": str(project)}
    records = project / "concurrent.jsonl"
    records.write_text(json.dumps(header) + "\n")
    # This writer follows Pi's unlocked O_APPEND protocol. Each writer uses multi-buffer records.
    with subprocess.Popen([BIN / "leanpi-agent-tests", "append-safety", records, "32"], env=env,
                          stderr=subprocess.PIPE) as lean, records.open("ab", buffering=0) as pi:
        for i in range(32):
            payload = {"type": "session_info", "id": f"pi-{i}", "timestamp": header["timestamp"],
                       "parentId": None, "name": "p" * 262144}
            data = (json.dumps(payload) + "\n").encode()
            assert pi.write(data) == len(data)
            time.sleep(0.002)
        assert lean.wait(5) == 0, lean.stderr.read().decode()
    lines = [json.loads(line) for line in records.read_text().splitlines()]
    assert len(lines) == 65 and sum(entry.get("name") == "p" * 262144 for entry in lines) == 32
    assert sum(entry.get("message", {}).get("content", "").endswith("x" * 262144) for entry in lines) == 32
    short_path = project / "short.jsonl"
    short_path.write_text(json.dumps(header) + "\n")
    short = subprocess.run([BIN / "leanpi-agent-tests", "append-safety", short_path, "1"], env=env,
                           preexec_fn=file_limit(512), capture_output=True, text=True, timeout=5)
    assert short.returncode != 0 and "Cannot append session record" in short.stderr, (
        f"S1 one append per record and checked short writes ({short.returncode}): {short.stderr}"
    )
    assert short_path.read_bytes().count(b"\n") == 1
    print("S1, S3, S4, S8, S15, S16 filesystem and shell regressions passed", flush=True)


class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *_):
        pass

    def do_POST(self):
        body = json.loads(self.rfile.read(int(self.headers["content-length"])))
        self.server.calls.append((self.path, body))
        messages = body["messages"]
        latest = next(m["content"] for m in reversed(messages) if m["role"] == "user")
        commands = {
            "shell settings": 'test "$SAFETY_PREFIX" = yes && printf yes > shell-completed',
            "hangup": "touch hangup-started; sleep 1; touch hangup-survived",
        }
        if latest in commands and messages[-1]["role"] == "user":
            result = {"tool_calls": [{"index": 0, "id": "safety-command", "type": "function",
                                      "function": {"name": "bash", "arguments": json.dumps({
                                          "command": commands[latest],
                                      })}}]}
            reason = "tool_calls"
        else:
            result = {"content": f"Safety reply for {latest}"}
            reason = "stop"
        events = [{"choices": [{"index": 0, "delta": result}]},
                  {"choices": [{"index": 0, "delta": {}, "finish_reason": reason}]}]
        data = "".join(f"data: {json.dumps(event)}\n\n" for event in events).encode() + b"data: [DONE]\n\n"
        self.send_response(200)
        self.send_header("Content-Type", "text/event-stream")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)


def provider_and_sessions(root, project, env):
    agent = Path(env["PI_CODING_AGENT_DIR"])
    project_config = project / ".pi"
    project_config.mkdir()
    settings = agent / "settings.json"
    settings.write_text(json.dumps({"defaultProvider": "openai", "defaultModel": "private-model"}))
    with http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
        server.calls = []
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            base = f"http://127.0.0.1:{server.server_port}"
            env = {**env, "OPENAI_BASE_URL": base + "/fallback", "OPENAI_API_KEY": "local-fixture",
                   "NO_PROXY": "127.0.0.1", "no_proxy": "127.0.0.1"}
            (agent / "models.json").write_text(json.dumps({
                "providers": {"openai": {"baseUrl": base + "/private"}},
            }))

            def prompt(text, *options, run_env=env, cwd=project):
                result = subprocess.run([BIN / "leanpi", "-p", *options, text], cwd=cwd, env=run_env,
                                        capture_output=True, text=True, timeout=5)
                assert result.returncode == 0, result.stderr
                return result.stdout

            session_dir = agent / "sessions" / ("--" + str(project)[1:].replace("/", "-") + "--")
            prompt("private first")
            prompt("private replay", "-c")
            _, body = server.calls[-1]
            assert all(path == "/private/chat/completions" for path, _ in server.calls) and [
                message["content"] for message in body["messages"] if message["role"] == "user"
            ] == ["private first", "private replay"], "S5 print replay uses the configured private endpoint"

            project_config.joinpath("settings.json").write_text('{"defaultTools":["+bash","+write","+edit"]}')
            project_config.joinpath("SYSTEM.md").write_text("Untrusted system text")
            project_config.joinpath("APPEND_SYSTEM.md").write_text("Untrusted addendum")
            (agent / "SYSTEM.md").write_text("Trusted global instructions")
            settings.write_text('{"defaultProvider":"openai","defaultModel":"private-model","defaultTools":["read"]}')
            outside = root / "outside"
            outside.mkdir()
            (agent / "trust.json").write_text(json.dumps({str(root): True, str(project): False}))
            (session,) = session_dir.glob("*.jsonl")
            prompt("resume untrusted", "--session", str(session), cwd=outside)
            _, body = server.calls[-1]
            assert "Trusted global instructions" in body["messages"][0]["content"]
            assert "Untrusted" not in body["messages"][0]["content"]
            assert [t["function"]["name"] for t in body["tools"]] == ["read"], (
                "S6 resume applies nearest trust decision to system prompt and tools"
            )
            (agent / "trust.json").write_text(json.dumps({str(root): True}))
            prompt("resume trusted", "--session", str(session), cwd=outside)
            _, body = server.calls[-1]
            assert "Untrusted system text" in body["messages"][0]["content"] and "Untrusted addendum" in body["messages"][0]["content"]
            assert {t["function"]["name"] for t in body["tools"]} == {"read", "bash", "write", "edit"}

            wrapper = project / "fixture-shell"
            wrapper.write_text('#!/bin/sh\nprintf used > wrapper-used\nexec /bin/bash "$@"\n')
            wrapper.chmod(0o700)
            project_config.joinpath("settings.json").write_text(json.dumps({
                "defaultTools": ["+bash"], "shellPath": str(wrapper), "shellCommandPrefix": "export SAFETY_PREFIX=yes",
            }))
            prompt("shell settings", "--no-session")
            assert (project / "wrapper-used").read_text() == "used" and (project / "shell-completed").read_text() == "yes", (
                "S7 bash runs through configured wrapper and prefix"
            )

            project_config.joinpath("settings.json").write_text('{"defaultTools":["+bash"]}')
            master, slave = pty.openpty()
            try:
                fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", 24, 80, 0, 0))
                saved = termios.tcgetattr(slave)
                with subprocess.Popen([BIN / "leanpi", "--no-session", "hangup"], cwd=project, env=env,
                                      stdin=slave, stdout=slave, stderr=slave) as child:
                    try:
                        output = bytearray()

                        def drain_until(predicate):
                            def check():
                                if select.select([master], [], [], 0.05)[0]:
                                    output.extend(os.read(master, 4096))
                                return predicate()

                            wait_for(check)

                        drain_until(lambda: (project / "hangup-started").exists())
                        child.send_signal(signal.SIGHUP)
                        drain_until(lambda: child.poll() is not None)
                        assert child.returncode == 130, f"S9 SIGHUP reaches shutdown: {output!r}"
                    finally:
                        if child.poll() is None:
                            child.kill()
                assert termios.tcgetattr(slave) == saved, "S9 SIGHUP restores terminal"
            finally:
                os.close(master)
                os.close(slave)
            time.sleep(1.1)
            assert not (project / "hangup-survived").exists(), "S9 SIGHUP stops the detached shell group"

            interactive = runpy.run_path("tests/mock.py")["interactive_terminal"]
            quiet_project = root / "quiet"
            quiet_project.mkdir()
            existing = list((agent / "sessions").glob("*/*.jsonl"))
            with interactive([], quiet_project, env) as tty:
                tty.wait("openai/private-model")
            assert list((agent / "sessions").glob("*/*.jsonl")) == existing, (
                "S11 quitting without chatting creates no session"
            )

            settings.write_text(json.dumps({"defaultProvider": "openai", "defaultModel": "private-model",
                                            "sessionDir": "../settings-store"}))
            by_settings, by_env, by_cli = (root / name for name in ("settings-store", "env-store", "cli-store"))
            prompt("settings store")
            env_override = {**env, "PI_CODING_AGENT_SESSION_DIR": "../env-store"}
            prompt("environment store", run_env=env_override)
            prompt("command line store", "--session-dir", "../cli-store", run_env=env_override)
            assert all(len(list(path.glob("*.jsonl"))) == 1 for path in (by_settings, by_env, by_cli))
            with interactive(["-c"], project, env_override) as tty:
                tty.wait("Safety reply for environment store")
                tty.send("fork target\r")
                tty.wait("Safety reply for fork target")
                tty.send("/fork\r")
                tty.wait("Fork from prompt")
                tty.send("fork target\r")
                tty.wait("Forked to new session")
                tty.send(b"\x03")
                tty.wait(lambda: "› fork target" not in tty.capture())
            assert len(list(by_env.glob("*.jsonl"))) == 2 and list((agent / "sessions").glob("*/*.jsonl")) == existing, (
                "S13 CLI, env and settings destinations govern creation, continue and forks"
            )
            print("S5, S6, S7, S9, S11, S13 local provider and PTY regressions passed", flush=True)
        finally:
            server.shutdown()
            thread.join()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="leanpi-safety-") as directory:
        root = Path(directory).resolve()
        project = root / "project"
        project.mkdir()
        agent = root / "agent"
        agent.mkdir()
        env = {key: value for key, value in os.environ.items()
               if key not in {"LEANPI_TEST_PORT", "LEANPI_TEST_TUI", "LEANPI_TEST_OAUTH_PORT",
                              "PI_CODING_AGENT_SESSION_DIR"}}
        env["PI_CODING_AGENT_DIR"] = str(agent)
        filesystem(project, env)
        provider_and_sessions(root, project, env)
