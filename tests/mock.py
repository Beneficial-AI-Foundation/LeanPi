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

    def do_POST(self):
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
        prompt = body["input"][0]["content"][0]["text"]
        assert body == {
            "model": "gpt-5.6-luna",
            "store": False,
            "stream": True,
            "instructions": "You are a helpful assistant.",
            "input": [{"role": "user", "content": [{"type": "input_text", "text": prompt}]}],
            "text": {"verbosity": "low"},
            "include": ["reasoning.encrypted_content"],
            "tool_choice": "auto",
            "parallel_tool_calls": True,
            "reasoning": {"effort": "none"},
        }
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
                out = subprocess.run([*cli, "say hi"], env=env, capture_output=True, timeout=5)
                assert out.returncode == 0 and out.stdout == "Hi! 👋\n".encode() and not out.stderr, (
                    f"Mock print mode failed with code {out.returncode}"
                )
                print('$ leanpi -p "say hi"  # local Codex mock')
                print(out.stdout.decode(), end="", flush=True)
                fail = subprocess.run([*cli, "fail"], env=env, capture_output=True, timeout=5)
                assert fail.returncode == 1 and not fail.stdout and fail.stderr == b"Codex returned HTTP 401\n"
                for key in (b"\x03", b"\x1b", None):
                    with terminal([*cli, "cancel"], env) as (child, master):
                        read_until(master, b"Hi")
                        if key is None:
                            child.send_signal(signal.SIGINT)
                        else:
                            os.write(master, key)
                        read_until(master, b"Request aborted")
                        assert child.wait(3) == 130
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
    default_auth = default / "auth.json"
    if (directory == default or auth.resolve().parent != directory
            or (default.exists() and os.path.samefile(directory, default))
            or (default_auth.exists() and auth.exists() and os.path.samefile(auth, default_auth))):
        raise ValueError("Live smoke testing requires credentials inside a disposable agent directory.")
    if not auth.is_file():
        raise ValueError("Log in separately to the disposable agent directory before live smoke testing.")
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
            [BIN / "leanpi", "-p", "Reply with exactly LEANPI_OK"],
            env=env, capture_output=True, timeout=60,
        )
        assert out.returncode == 0 and out.stdout.strip() == b"LEANPI_OK", "Live smoke test failed"
        print("Live Codex smoke test passed with disposable credentials")
