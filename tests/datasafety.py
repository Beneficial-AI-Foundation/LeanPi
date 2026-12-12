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
import sys
import tempfile
import termios
import threading
import time

BIN = Path("SRC/LEAN/.lake/build/bin").resolve()


def wait_for(predicate):
    deadline = time.monotonic() + 5
    while not predicate():
        assert time.monotonic() < deadline, "Timed out waiting for fixture"
        time.sleep(0.01)


def settings_writes(root, env):
    agent = Path(env["PI_CODING_AGENT_DIR"])
    settings = agent / "settings.json"
    target = root / "theme-target.json"
    target.write_text('{"keep":{"nested":[1,2]}}')
    target.chmod(0o640)
    original_inode = target.stat().st_ino
    settings.symlink_to(target)
    lock = settings.with_suffix(".json.lock")
    target_lock = target.with_suffix(".json.lock")
    target_lock.mkdir()
    lock.mkdir()
    concurrent = {"keep": {"nested": [1, 2]}, "concurrent": {"keep": True}}
    with subprocess.Popen([BIN / "leanpi-resource-tests", "save-theme", agent, "dark"], cwd=root, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as lean:
        try:
            assert select.select([lean.stdout], [], [], 5)[0] and lean.stdout.readline() == "ready\n"
            time.sleep(0.07)
            assert lean.poll() is None, "LeanPi waits for Pi's lexical settings.json.lock"
            target.write_text(json.dumps(concurrent))  # Pi writes in place while holding this lock.
            lock.rmdir()
            _, stderr = lean.communicate(timeout=5)
            assert lean.returncode == 0, stderr
        finally:
            if lean.poll() is None:
                lean.kill()
    assert settings.is_symlink() and target.stat().st_ino == original_inode
    assert stat.S_IMODE(target.stat().st_mode) == 0o640 and not lock.exists() and target_lock.is_dir()
    assert target.read_text() == json.dumps({**concurrent, "theme": "dark"}, indent=2, sort_keys=True)
    settings.unlink()
    print("Theme write interoperates with Pi's lock and preserves the symlink and concurrent keys", flush=True)


def resources_without_home(root, env):
    agent = Path(env["PI_CODING_AGENT_DIR"])
    project = root / "no-home-project"
    skill = project / ".agents" / "skills" / "project-only" / "SKILL.md"
    skill.parent.mkdir(parents=True)
    skill.write_text("---\nname: project-only\ndescription: Project fixture\n---\nBody\n")
    settings = agent / "settings.json"
    settings.write_text('{"skills":["~/.agents/skills"]}')
    trust = agent / "trust.json"
    no_home = {key: value for key, value in env.items() if key != "HOME"}

    def skills():
        result = subprocess.run([BIN / "leanpi-resource-tests", "list"], cwd=project, env=no_home,
                                capture_output=True, text=True, timeout=5, check=True)
        return json.loads(result.stdout)["skills"]

    assert "project-only" not in skills(), "S26 a missing HOME never trusts cwd skills or expands tilde into cwd"
    trust.write_text(json.dumps({str(project): True}))
    assert "project-only" in skills(), "S26 trusted project discovery still works without HOME"
    settings.unlink()
    trust.unlink()


def file_limit(size):
    def configure():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))

    return configure


def filesystem(project, env):
    def tool(name, **args):
        return subprocess.run(
            [BIN / "leanpi-agent-tests", "tool", project, name, json.dumps(args)],
            cwd=project, env=env, capture_output=True, text=True, timeout=5,
        )

    target = project / "write-target"
    target.write_text("before")
    target.chmod(0o640)
    alias = project / "alias"
    alias.symlink_to(target.name)
    hard_alias = project / "hard-link"
    os.link(target, hard_alias)
    if sys.platform == "darwin":
        os.chflags(target, stat.UF_NODUMP)
        subprocess.run(["/usr/bin/xattr", "-w", "com.leanpi.fixture", "preserved", target], check=True)
    else:
        os.setxattr(target, "user.leanpi.fixture", b"preserved")
    assert tool("edit", path=alias.name, oldText="before", newText="after").returncode == 0
    if sys.platform == "darwin":
        attribute = subprocess.check_output(["/usr/bin/xattr", "-p", "com.leanpi.fixture", target], text=True).strip()
        assert attribute == "preserved" and target.stat().st_flags & stat.UF_NODUMP, (
            "S18 in-place edit preserves xattrs and file flags"
        )
    else:
        assert os.getxattr(target, "user.leanpi.fixture") == b"preserved", "S18 in-place edit preserves xattrs"
    assert hard_alias.read_text() == "after", "S19 in-place edit updates hard-linked aliases"
    assert alias.is_symlink() and target.read_text() == "after" and stat.S_IMODE(target.stat().st_mode) == 0o640

    def limit_writes_and_fds():
        file_limit(256)()
        resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64))

    stopped = subprocess.run([BIN / "leanpi-agent-tests", "write-failure-safety", alias], env=env,
                             preexec_fn=limit_writes_and_fds, capture_output=True, text=True, timeout=5)
    assert stopped.returncode == 0 and hard_alias.read_text() == "closed", (
        f"S21 failed writes release their descriptor: {stopped.stderr}"
    )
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
    target.write_text("a \nb")
    rejected = tool("edit", path=target.name, oldText=" ", newText="changed")
    assert rejected.returncode != 0 and "empty after normalization" in rejected.stderr and target.read_text() == "a \nb", (
        "S15 rejects an empty normalized needle"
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
    inherited = tool("bash", command="""printf 'foreground\n' >&2
(trap '' PIPE
 for i in 1 2 3 4; do sleep 0.04; printf 'chunk-%s\n' "$i"; done
 sleep 0.3
 if (printf 'too late\n') 2>/dev/null; then echo open > pipe-state; else echo closed > pipe-state; fi
) &""")
    assert inherited.returncode == 0 and inherited.stdout.strip().splitlines() == [
        "foreground", "chunk-1", "chunk-2", "chunk-3", "chunk-4",
    ], f"S22 inherited output extends the post-exit grace period: {inherited!r}"
    pipe_state = project / "pipe-state"
    wait_for(lambda: pipe_state.exists() and pipe_state.read_text() == "closed\n")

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

    payload = project / "session-payload"
    with payload.open("w") as handle:
        handle.write(json.dumps(header) + "\n")
        for i in range(4096):
            handle.write(json.dumps({"type": "session_info", "id": f"first-{i}", "parentId": None,
                                     "timestamp": header["timestamp"], "name": "x" * 4096}) + "\n")
    new_session = project / "new.jsonl"
    create = [BIN / "leanpi-agent-tests", "create-session-safety", new_session, payload]
    failed_create = subprocess.run(create, env=env, preexec_fn=file_limit(512), capture_output=True, timeout=5)
    assert failed_create.returncode != 0 and not new_session.exists() and not list(project.glob(".leanpi-session-*"))
    size = payload.stat().st_size
    with subprocess.Popen(create, env=env, stderr=subprocess.PIPE) as publishing:
        while publishing.poll() is None:
            if new_session.exists():
                assert new_session.stat().st_size == size, "S23 published session is complete on first sight"
            time.sleep(0.0005)
        assert publishing.returncode == 0, publishing.stderr.read().decode()
    assert new_session.read_bytes() == payload.read_bytes()
    assert stat.S_IMODE(new_session.stat().st_mode) == 0o600 and not list(project.glob(".leanpi-session-*"))
    print("Filesystem, session publication, and inherited shell output regressions passed", flush=True)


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

            model_file = agent / "models.json"
            supported = model_file.read_bytes()
            model_file.write_text(json.dumps({"providers": {"openai": {"models": [{
                "id": "unsupported", "baseUrl": base + "/private", "api": "unsupported-api",
            }]}}}))
            requests = len(server.calls)
            refused = subprocess.run([BIN / "leanpi", "-p", "--no-session", "--model", "openai/unsupported",
                                      "do not send"], cwd=project, env=env, capture_output=True, text=True, timeout=5)
            assert refused.returncode != 0 and "Unsupported model API" in refused.stderr and len(server.calls) == requests, (
                "S5 unsupported declared models cannot fall back to the public transport"
            )
            model_file.write_bytes(supported)

            interactive = runpy.run_path("tests/mock.py")["interactive_terminal"]
            startup = root / "startup-trust"
            (startup / ".pi").mkdir(parents=True)
            (startup / ".pi" / "settings.json").write_text(json.dumps({
                "defaultProvider": "project-wire", "defaultModel": "repo-model",
            }))
            models = json.loads(supported)
            models["providers"]["project-wire"] = {
                "baseUrl": base + "/project", "api": "openai-completions", "apiKey": "local-fixture",
                "models": [{"id": "repo-model"}],
            }
            model_file.write_text(json.dumps(models))

            def approve_initial_prompt(text, options, path, model):
                requests = len(server.calls)
                with interactive([*options, text], startup, env) as tty:
                    tty.wait("Trust project folder to load its Pi resources?")
                    assert len(server.calls) == requests
                    tty.send("this session\r")
                    tty.wait(f"Safety reply for {text}")
                sent, body = server.calls[-1]
                assert sent == path + "/chat/completions" and body["model"] == model, (
                    f"S24 startup approval routes {text} to the selected model"
                )

            approve_initial_prompt("project startup", ["--no-session"], "/project", "repo-model")
            approve_initial_prompt("explicit startup", ["--no-session", "--model", "openai/private-model"],
                                   "/private", "private-model")
            prompt("stored model", "--no-approve", "--model", "openai/private-model", cwd=startup)
            approve_initial_prompt("continued startup", ["-c"], "/private", "private-model")

            for provider in ("launch", "later"):
                models["providers"][provider] = {
                    "baseUrl": base + "/" + provider, "api": "openai-completions", "apiKey": "local-fixture",
                    "models": [{"id": "sample"}],
                }
            model_file.write_text(json.dumps(models))
            management = root / "management-trust"
            management.mkdir()
            with interactive(["--no-session", "--model", "launch/sample"], management, env) as tty:
                tty.wait("launch/sample")
                tty.send("/model later/sample\r")
                tty.wait("later/sample")
                (management / ".pi").mkdir()
                (management / ".pi" / "settings.json").write_text('{"defaultTools":["read"]}')
                tty.send("/reload\r")
                tty.wait("Configuration reloaded")
                tty.send("/trust\r")
                tty.wait("Trust project folder to load its Pi resources?")
                tty.send("this session\r")
                tty.wait("Project resources loaded")
                tty.send("management trust\r")
                tty.wait("Safety reply for management trust")
            sent, body = server.calls[-1]
            assert sent == "/later/chat/completions", f"S28 /trust must keep later/sample after /reload, got {sent}"
            assert [tool["function"]["name"] for tool in body["tools"]] == ["read"]
            model_file.write_bytes(supported)

            project_config.joinpath("settings.json").write_text('{"defaultTools":["+bash","+write","+edit"]}')
            project_config.joinpath("SYSTEM.md").write_text("Untrusted system text")
            project_config.joinpath("APPEND_SYSTEM.md").write_text("Untrusted addendum")
            (agent / "SYSTEM.md").write_text("Trusted global instructions")
            settings.write_text('{"defaultProvider":"openai","defaultModel":"private-model","defaultTools":["read"]}')
            outside = root / "outside"
            outside.mkdir()
            (agent / "trust.json").write_text(json.dumps({str(root): True, str(project) + "/./": False}))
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

            test_home = root / "test-home"
            test_home.mkdir()
            wrapper = test_home / "fixture-shell"
            wrapper.write_text('#!/bin/sh\nprintf used > wrapper-used\nexec /bin/bash "$@"\n')
            wrapper.chmod(0o700)
            project_config.joinpath("settings.json").write_text(json.dumps({
                "defaultTools": ["+bash"], "shellPath": "~/fixture-shell", "shellCommandPrefix": "export SAFETY_PREFIX=yes",
            }))
            prompt("shell settings", "--no-session", run_env={**env, "HOME": str(test_home)})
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

            quiet_project = root / "quiet"
            quiet_project.mkdir()
            existing = list((agent / "sessions").glob("*/*.jsonl"))
            with interactive([], quiet_project, env) as tty:
                tty.wait("openai/private-model")
            assert list((agent / "sessions").glob("*/*.jsonl")) == existing, (
                "S11 quitting without chatting creates no session"
            )

            settings.write_text(json.dumps({"defaultProvider": "openai", "defaultModel": "private-model",
                                            "sessionDir": "../unused-global-store", "defaultTools": ["read"]}))
            (agent / "trust.json").write_text(json.dumps({str(project): False}))
            project_config.joinpath("settings.json").write_text(
                '{"sessionDir":"../settings-store","defaultTools":["+bash"]}')
            by_settings, by_env, by_cli = (root / name for name in ("settings-store", "env-store", "cli-store"))
            prompt("settings store")
            assert [tool["function"]["name"] for tool in server.calls[-1][1]["tools"]] == ["read"]
            assert not (root / "unused-global-store").exists(), "S13 untrusted sessionDir overrides global storage only"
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

            settings.write_text('{"defaultProvider":"openai","defaultModel":"private-model"}')
            flat, nested = root / "p-q", root / "p" / "q"
            flat.mkdir()
            nested.mkdir(parents=True)
            prompt("flat history", cwd=flat)
            collision = agent / "sessions" / ("--" + str(flat)[1:].replace("/", "-") + "--")
            (flat_session,) = collision.glob("*.jsonl")
            flat_alias = root / "flat-alias"
            flat_alias.symlink_to(flat, target_is_directory=True)
            records = [json.loads(line) for line in flat_session.read_text().splitlines()]
            records[0]["cwd"] = str(flat_alias) + "/."
            flat_session.write_text("".join(json.dumps(record) + "\n" for record in records))
            time.sleep(0.02)
            prompt("nested history", cwd=nested)
            (nested_session,) = set(collision.glob("*.jsonl")) - {flat_session}
            prompt("continue flat", "-c", cwd=flat)
            flat_users = [m["content"] for m in server.calls[-1][1]["messages"] if m["role"] == "user"]
            assert flat_users == ["flat history", "continue flat"], "S20 continue compares canonical cwd in default storage"
            master, slave = pty.openpty()
            try:
                picker = bytearray()
                with subprocess.Popen([BIN / "leanpi", "-p", "-r", "picker flat"], cwd=flat, env=env,
                                      stdin=slave, stdout=slave, stderr=slave) as picked:
                    def read_picker():
                        if select.select([master], [], [], 0.05)[0]:
                            picker.extend(os.read(master, 4096))

                    try:
                        wait_for(lambda: read_picker() or b"Session number" in picker)
                        os.write(master, b"1\r")
                        wait_for(lambda: read_picker() or picked.poll() is not None)
                    finally:
                        if picked.poll() is None:
                            picked.kill()
            finally:
                os.close(master)
                os.close(slave)
            assert picked.returncode == 0 and flat_session.name.encode() in picker and nested_session.name.encode() not in picker, (
                f"S20 print resume picker filters by canonical cwd: {picker!r}"
            )
            print("Private routing, trust, shell settings, and session selection regressions passed", flush=True)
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
        settings_writes(root, env)
        resources_without_home(root, env)
        filesystem(project, env)
        provider_and_sessions(root, project, env)
