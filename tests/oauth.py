"""Exercise OAuth and Codex using only loopback endpoints and temporary credentials."""

import base64
from contextlib import contextmanager
import fcntl
import hashlib
import http.client
import http.server
import json
import os
from pathlib import Path
import pty
import re
import select
import stat
import struct
import subprocess
import sys
import tempfile
import termios
import threading
import time
from urllib.parse import parse_qs, urlencode, urlsplit

CLI = Path("SRC/LEAN/.lake/build/bin/leanpi").resolve()
SSE = Path("SRC/LEAN/testdata/codex.sse").read_bytes()
CLIENT_ID = "app_EMoamEEZ73f0CkXaXp7hrann"
REDIRECT = "http://localhost:1455/auth/callback"
OTHER = {"type": "api_key", "key": "$FIXTURE_KEY", "env": {"FIXTURE_KEY": "fixture-key"},
         "extra": {"keep": [True, 1, None]}}


def base64url(data):
    return base64.urlsafe_b64encode(data).decode().rstrip("=")


def bearer(label, account="leanpi-test"):
    claim = {"https://api.openai.com/auth": {"chatgpt_account_id": account}, "fixture": label}
    return "leanpi-test." + base64url(json.dumps(claim).encode()) + ".invalid"


class Mock(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def send(self, status, body, content_type="application/json"):
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_POST(self):
        body = self.rfile.read(int(self.headers["Content-Length"]))
        if self.path == "/backend-api/codex/responses":
            request = json.loads(body)
            prompt = request["input"][0]["content"][0]["text"]
            if prompt.startswith("extra account"):
                assert request["model"] == "gpt-6.2-sol"
            if prompt == "reject interactive":
                assert request["model"] == "gpt-6.1-terra" and request["reasoning"]["effort"] == "xhigh"
            auth = self.headers["Authorization"]
            assert self.headers["chatgpt-account-id"] == "leanpi-test"
            with self.server.guard:
                self.server.requests.append((prompt, auth))
            if prompt == "switch account" and auth == "Bearer " + bearer("rejected"):
                fixture(self.server.directory / "auth.json", "new-account", "fixture-new-account",
                        4102444800000, account="leanpi-other")
                self.send(401, b'{"error":"fixture unauthorized"}')
                return
            if prompt in ("reject", "reject interactive") and auth == "Bearer " + bearer("rejected"):
                self.send(401, b'{"error":"fixture unauthorized"}')
            else:
                self.send(200, SSE, "text/event-stream")
            return
        assert self.path == "/oauth/token"
        assert self.headers["Content-Type"] == "application/x-www-form-urlencoded"
        params = {k: v[0] for k, v in parse_qs(body.decode()).items()}
        assert params.pop("client_id") == CLIENT_ID
        grant = params.pop("grant_type")
        if grant == "authorization_code":
            assert params.pop("redirect_uri") == REDIRECT
            verifier = params.pop("code_verifier")
            assert re.fullmatch(r"[A-Za-z0-9_-]{43}", verifier)
            code = params.pop("code")
            assert not params
            with self.server.guard:
                challenge = self.server.challenges.pop(code)
            assert base64url(hashlib.sha256(verifier.encode()).digest()) == challenge
            label, refresh = "login", "fixture-login"
        else:
            assert grant == "refresh_token"
            refresh = params.pop("refresh_token")
            assert not params
            with self.server.guard:
                self.server.refreshes.append(refresh)
                assert self.server.refreshes.count(refresh) == 1, "Reused a rotated refresh token"
            assert (self.server.directory / "auth.json.lock").is_dir()
            if refresh == "fixture-concurrent":
                self.server.refresh_started.set()
                assert self.server.finish_refresh.wait(5)
            if refresh == "fixture-bad-response":
                self.send(200, b'{"access_token":"fixture-redact-me","refresh_token":"fixture-drop-me"}')
                return
            if refresh == "fixture-install-failure":
                os.chflags(self.server.directory / "auth.json", stat.UF_IMMUTABLE)
            label, refresh = "rotated", refresh + "-rotated"
        token = {"access_token": bearer(label), "refresh_token": refresh, "expires_in": 3600}
        self.send(200, json.dumps(token).encode())


@contextmanager
def tty(args, env):
    master, slave = pty.openpty()
    try:
        fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", 24, 100, 0, 0))
        saved = termios.tcgetattr(slave)
        with subprocess.Popen([CLI, *args], cwd=env["HOME"], stdin=slave, stdout=slave, stderr=slave, env=env) as proc:
            try:
                yield proc, master
                assert termios.tcgetattr(slave) == saved
            finally:
                if proc.poll() is None:
                    proc.kill()
    finally:
        os.close(master)
        os.close(slave)


def read_until(fd, needle):
    result = b""
    deadline = time.monotonic() + 7
    while needle not in result:
        ready, _, _ = select.select([fd], [], [], max(0, deadline - time.monotonic()))
        assert ready, f"Timed out waiting for {needle!r}"
        result += os.read(fd, 4096)
    return result


def browser_cancel_check():
    with tempfile.TemporaryDirectory(prefix="leanpi-browser-", dir="/tmp") as temporary:
        root = Path(temporary)
        browser = root / "browser"
        started, stop, finished = (root / f"browser-{phase}" for phase in ("started", "stop", "finished"))
        browser.write_text(
            ': > "$HOME/browser-started"\n'
            'for interval in $(seq 200); do\n'
            '    [ -e "$HOME/browser-stop" ] && break\n'
            '    sleep 0.1\n'
            'done\n'
            ': > "$HOME/browser-finished"\n'
        )
        env = {
            "HOME": temporary, "PI_CODING_AGENT_DIR": temporary, "PATH": os.defpath,
            "DE": "generic", "BROWSER": f"/bin/sh {browser}", "TERM": "xterm",
        }

        def wait_for(marker):
            deadline = time.monotonic() + 5
            while not marker.exists():
                assert time.monotonic() < deadline, f"Timed out waiting for {marker.name}"
                time.sleep(0.02)

        try:
            with tty(["--login", "openai-codex"], env) as (proc, fd):
                read_until(fd, b"press Enter.")
                wait_for(started)
                os.write(fd, b"\x1b")
                read_until(fd, b"Login cancelled")
                assert proc.wait(5) == 1 and not finished.exists()
                assert not (root / "auth.json").exists()
        finally:
            stop.touch()
            if started.exists():
                wait_for(finished)
    print("Linux login cancels while xdg-open is waiting for its browser.", flush=True)


def authorization(fd, server, code):
    output = read_until(fd, b"press Enter.")
    authorize = re.search(rb"http://127\.0\.0\.1:\d+/oauth/authorize\?[^\r\n]+", output)
    assert authorize, "Missing authorization URL"
    parts = urlsplit(authorize.group().decode())
    assert parts.netloc == f"127.0.0.1:{server.server_port}"
    params = {k: v[0] for k, v in parse_qs(parts.query).items()}
    challenge, state = params.pop("code_challenge"), params.pop("state")
    assert re.fullmatch(r"[A-Za-z0-9_-]{43}", challenge)
    assert re.fullmatch(r"[0-9a-f]{32}", state)
    assert params == {
        "response_type": "code", "client_id": CLIENT_ID, "redirect_uri": REDIRECT,
        "scope": "openid profile email offline_access", "code_challenge_method": "S256",
        "id_token_add_organizations": "true", "codex_cli_simplified_flow": "true", "originator": "pi",
    }
    if code is not None:
        with server.guard:
            server.challenges[code] = challenge
    match = re.search(rb"Mock callback listening on port (\d+)", output)
    assert match, "Missing callback listener"
    return state, int(match[1])


def callback(port, path, expected):
    client = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
    try:
        client.request("GET", path)
        result = client.getresponse()
        assert result.status == expected
        assert result.headers["Cache-Control"] == "no-store"
        return result.read()
    finally:
        client.close()


def load_auth(auth):
    return json.loads(auth.read_text(encoding="utf-8-sig"))


def fixture(auth, label, refresh, expires, account="leanpi-test"):
    auth.write_text("\ufeff" + json.dumps({
        "another-provider": OTHER,
        "openai-codex": {"type": "oauth", "access": bearer(label, account), "refresh": refresh,
                         "expires": expires, "extra": ["preserve provider extension"]},
    }), encoding="utf-8")
    auth.chmod(0o600)


def verify_login(auth, other=OTHER):
    data = load_auth(auth)
    assert data.get("another-provider") == other
    credential = data["openai-codex"]
    assert set(credential) == {"type", "access", "refresh", "expires", "accountId"}
    assert credential["type"] == "oauth" and credential["accountId"] == "leanpi-test"
    assert credential["access"] == bearer("login") and credential["refresh"] == "fixture-login"
    assert abs(credential["expires"] - int(time.time() * 1000) - 3600000) < 10000
    assert stat.S_IMODE(auth.stat().st_mode) == 0o600


def login_checks(auth, env, server):
    code = "fixture+callback/code="
    with tty(["--login", "openai-codex"], env) as (proc, fd):
        state, port = authorization(fd, server, code)
        callback(port, "/unrelated", 404)
        callback(port, "/auth/callback?state=wrong", 400)
        callback(port, "/auth/callback?" + urlencode({"state": state}), 400)
        path = "/auth/callback?" + urlencode({"state": state, "code": code})
        assert b"Signed in to OpenAI" in callback(port, path, 200)
        read_until(fd, b"Signed in to OpenAI Codex")
        assert proc.wait(5) == 0
    verify_login(auth, other=None)
    print("$ leanpi --login openai-codex  # loopback mock", flush=True)
    print("Opened mock authorization URL. Callback rejected the wrong route, state, and missing code.",
          flush=True)
    print("Accepted callback, verified PKCE at token exchange, and stored Pi-compatible credentials.",
          flush=True)

    data = load_auth(auth)
    data["another-provider"] = OTHER
    auth.write_text(json.dumps(data), encoding="utf-8")
    old = auth.read_bytes()
    with tty(["--login", "openai-codex"], env) as (proc, fd):
        authorization(fd, server, None)
        os.write(fd, (REDIRECT + "?code=fixture-denied&%73tate=wrong\r").encode())
        assert b"fixture-denied" not in read_until(fd, b"State mismatch")
        assert proc.wait(5) == 1
    assert auth.read_bytes() == old

    for mode in ("redirect", "raw code", "code and state", "query"):
        code = "fixture+paste/" + mode
        with tty(["--login", "openai-codex"], env) as (proc, fd):
            state, _ = authorization(fd, server, code)
            query = urlencode({"state": state, "code": code})
            value = {"redirect": REDIRECT + "?" + query, "raw code": code,
                     "code and state": f"{code}#{state}", "query": query}[mode]
            os.write(fd, (value + "\r").encode())
            assert code.encode() not in read_until(fd, b"Signed in to OpenAI Codex")
            assert proc.wait(5) == 0
        verify_login(auth)

    with tty(["--model", "openai-codex/gpt-6.1-sol", "--thinking", "high"], env) as (proc, fd):
        read_until(fd, b"openai-codex")
        os.write(fd, b"/login openai-codex\r")
        authorization(fd, server, "fixture-tui")
        os.write(fd, b"fixture-tui\r")
        read_until(fd, b"Signed in to OpenAI Codex")
        verify_login(auth)
        os.write(fd, b"/model openai-codex/gpt-6.1-terra\r")
        read_until(fd, b"openai-codex/gpt-6.1-terra")
        os.write(fd, b"\x1b[Z")
        read_until(fd, b"thinking xhigh")
        fixture(auth, "rejected", "fixture-tui-401", 4102444800000)
        os.write(fd, b"reject interactive\r")
        read_until(fd, b"21 tokens")
        assert server.requests[-2:] == [
            ("reject interactive", "Bearer " + bearer("rejected")),
            ("reject interactive", "Bearer " + bearer("rotated")),
        ]
        assert load_auth(auth)["openai-codex"]["refresh"] == "fixture-tui-401-rotated"
        os.write(fd, b"/logout openai-codex\r")
        read_until(fd, b"Signed out of OpenAI Codex")
        os.write(fd, b"/model openai-codex\r")
        read_until(fd, b"No matches")
        os.write(fd, b"\x1b[27u\x04")
        read_until(fd, b"\x1b[?1049l")
        assert proc.wait(5) == 0
    assert load_auth(auth) == {"another-provider": OTHER}
    subprocess.run([CLI, "--logout", "openai-codex"], env=env, timeout=5, check=True, capture_output=True)
    assert load_auth(auth) == {"another-provider": OTHER}
    print("Pasted redirect and code, mismatched pasted state, TUI login/logout, and repeated CLI logout passed.",
          flush=True)
    print("Real TUI selected a Codex model, cycled thinking, and retried HTTP 401 with rotated credentials.", flush=True)


def refresh_checks(auth, env, server):
    request_start, refresh_start = len(server.requests), len(server.refreshes)
    fixture(auth, "old", "fixture-concurrent", 1)
    lock = auth.with_suffix(".json.lock")
    lock.mkdir()
    stale = time.time() - 32
    os.utime(lock, (stale, stale))
    inode = auth.stat().st_ino
    old = auth.read_bytes()
    alias = auth.parent / "alias"
    alias.symlink_to(auth.parent, target_is_directory=True)
    with subprocess.Popen([CLI, "-p", "first"], env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as first:
        try:
            assert server.refresh_started.wait(5), "First process did not enter the refresh under the lock"
            acquired_mtime = lock.stat().st_mtime_ns
            with subprocess.Popen([CLI, "-p", "second"], env={**env, "PI_CODING_AGENT_DIR": str(alias)},
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE) as second:
                try:
                    deadline = time.monotonic() + 4
                    while lock.stat().st_mtime_ns == acquired_mtime and time.monotonic() < deadline:
                        time.sleep(0.025)
                    assert lock.stat().st_mtime_ns > acquired_mtime, "Refresh did not renew the lock"
                    assert second.poll() is None and auth.read_bytes() == old
                    server.finish_refresh.set()
                    for proc in (first, second):
                        stdout, stderr = proc.communicate(timeout=7)
                        assert proc.returncode == 0 and stdout == "Hi! 👋\n".encode() and not stderr
                finally:
                    if second.poll() is None:
                        second.kill()
        finally:
            server.finish_refresh.set()
            if first.poll() is None:
                first.kill()
    data = load_auth(auth)
    assert auth.stat().st_ino != inode and not lock.exists()
    assert data["openai-codex"]["refresh"] == "fixture-concurrent-rotated"
    assert data["openai-codex"]["extra"] == ["preserve provider extension"]
    assert data["another-provider"] == OTHER
    assert server.refreshes[refresh_start:] == ["fixture-concurrent"]
    assert {prompt for prompt, _ in server.requests[request_start:]} == {"first", "second"}
    assert all(token == "Bearer " + bearer("rotated") for _, token in server.requests[request_start:])

    def run(prompt):
        return subprocess.run([CLI, "-p", prompt], env=env, capture_output=True, timeout=7)

    fixture(auth, "old", "fixture-near-expiry", int(time.time() * 1000) + 120000)
    assert run("soon").returncode == 0
    assert load_auth(auth)["openai-codex"]["refresh"] == "fixture-near-expiry-rotated"
    fixture(auth, "rejected", "fixture-401", 4102444800000)
    assert run("reject").returncode == 0
    assert server.requests[-2:] == [
        ("reject", "Bearer " + bearer("rejected")), ("reject", "Bearer " + bearer("rotated"))]
    assert load_auth(auth)["openai-codex"]["refresh"] == "fixture-401-rotated"
    assert server.refreshes[refresh_start:] == ["fixture-concurrent", "fixture-near-expiry", "fixture-401"]
    print("Expired and near-expiry refresh, 401 replay, stale lock, and concurrent rotation passed.", flush=True)

    fixture(auth, "rejected", "fixture-switch-account", 4102444800000)
    requests, refreshes = len(server.requests), len(server.refreshes)
    result = run("switch account")
    assert result.returncode == 1 and not result.stdout and b"Codex account changed" in result.stderr
    assert server.requests[requests:] == [("switch account", "Bearer " + bearer("rejected"))]
    assert len(server.refreshes) == refreshes
    print("401 does not replay a prompt after an account switch.", flush=True)

    fixture(auth, "old", "fixture-bad-response", 1)
    old = auth.read_bytes()
    result = run("malformed response")
    assert result.returncode == 1 and result.stderr == b"Invalid OpenAI Codex token refresh response\n"
    assert auth.read_bytes() == old and not lock.exists()
    for malformed in ('{"openai-codex":', '{"openai-codex":{"type":"oauth","access":4}}'):
        auth.write_text(malformed, encoding="utf-8")
        result = run("malformed fixture")
        assert result.returncode == 1 and b"auth.json" in result.stderr
        assert auth.read_text(encoding="utf-8") == malformed
    assert not list(auth.parent.glob(".auth.*"))
    print("Malformed auth.json and token responses preserve the original file and redact errors.", flush=True)

    # The immutable-flag fixture uses Darwin chflags. The Linux suite covers
    # the other refresh, error and logout cases with disposable credentials.
    if sys.platform == "darwin":
        fixture(auth, "old", "fixture-install-failure", 1)
        auth.chmod(0o640)
        old = auth.read_bytes()
        try:
            result = run("install failure")
        finally:
            os.chflags(auth, 0)
        recovery, = auth.parent.glob(".auth.*/auth.json")
        assert result.returncode == 1 and not result.stdout
        assert str(recovery.resolve()).encode() in result.stderr and b"fixture-" not in result.stderr
        assert auth.read_bytes() == old and not lock.exists()
        assert stat.S_IMODE(recovery.stat().st_mode) == 0o600
        assert load_auth(recovery)["openai-codex"]["refresh"] == "fixture-install-failure-rotated"
        print("Failed atomic install retains the rotated credential in a private recovery file.", flush=True)


def logout_permission_check(auth, env):
    fixture(auth, "old", "fixture-logout", 4102444800000)
    logout_env = {key: value for key, value in env.items() if key != "LEANPI_TEST_OAUTH_PORT"}
    auth.parent.chmod(0o600)
    try:
        result = subprocess.run([CLI, "--logout", "openai-codex"], env=logout_env, capture_output=True, timeout=5)
    finally:
        auth.parent.chmod(0o700)
    assert result.returncode == 1 and not result.stdout and result.stderr
    assert load_auth(auth)["openai-codex"]["refresh"] == "fixture-logout"
    print("Logout reports an inaccessible auth.json without removing the credential.", flush=True)


def extra_account_checks(auth, env, server):
    env = {**env, "MULTI_SUB": "openai-codex:3"}
    provider = "openai-codex-2"
    model_id = "gpt-6.2-sol"
    settings = {"defaultProvider": provider, "defaultModel": model_id}
    config = {"subscriptions": [{"provider": "openai-codex", "index": 2, "label": "Work"},
                                {"provider": "openai-codex", "index": 0}]}
    cached = {"openai-codex": {"models": [{"id": model_id, "name": "GPT-6.2 Sol", "contextWindow": 500000},
                                         {"id": "unregistered", "name": "Unregistered"}]}}
    for name, data in (("settings", settings), ("multi-pass", config), ("models-store", cached)):
        (auth.parent / f"{name}.json").write_text(json.dumps(data), encoding="utf-8")

    def credential(label, expires=4102444800000):
        return {"type": "oauth", "access": bearer(label), "refresh": f"fixture-{label}", "expires": expires}

    before = '\ufeff{\n  "openai-codex" : ' + json.dumps(credential("base"), indent=4) + ',\n'
    after = ',\n  "another-provider" : {"extra":"英国, }"},\n' + ",\n".join(
        f'  "openai-codex-{index}" : ' + json.dumps(credential(f"account-{index}"), indent=4)
        for index in (3, 4, 9)
    ) + '\n}\n'
    target = f'  "{provider}" : '

    def set_token(expires):
        auth.write_bytes((before + target + json.dumps(credential("account-2", expires)) + after).encode())

    def run(*args, input=b""):
        result = subprocess.run([CLI, "--no-session", *args], cwd=auth.parent, env=env,
                                input=input, capture_output=True, timeout=8, check=True)
        assert not result.stderr, result.stderr
        return result.stdout

    set_token(4102444800000)
    start = len(server.refreshes)
    assert run("-p", "extra account print") == "Hi! 👋\n".encode()
    assert server.requests[-1] == ("extra account print", "Bearer " + bearer("account-2"))
    assert len(server.refreshes) == start

    set_token(1)
    assert run("-p", "extra account refreshed") == "Hi! 👋\n".encode()
    assert server.requests[-1] == ("extra account refreshed", "Bearer " + bearer("rotated"))
    assert server.refreshes[start:] == ["fixture-account-2"]
    assert load_auth(auth)[provider]["refresh"] == "fixture-account-2-rotated"
    contents = auth.read_bytes()
    assert contents.startswith((before + target).encode()) and contents.endswith(after.encode())

    events = [json.loads(line) for line in run("--mode", "json", "extra account JSON").splitlines()]
    message = next(event["message"] for event in events if event["type"] == "message_end"
                   and event["message"]["role"] == "assistant")
    assert (message["provider"], message["model"]) == (provider, model_id)
    assert server.requests[-1] == ("extra account JSON", "Bearer " + bearer("rotated"))

    rpc_input = b'{"type":"get_state"}\n{"type":"get_available_models"}\n'
    state, available = [json.loads(line)["data"] for line in run("--mode", "rpc", input=rpc_input).splitlines()]
    assert state["model"]["provider"] == provider
    assert state["model"]["name"] == "GPT-6.2 Sol (#2)"
    assert state["model"]["contextWindow"] == 500000
    models = [model for model in available["models"] if model["api"] == "openai-codex-responses"]
    assert {model["provider"] for model in models} == {
        "openai-codex", provider, "openai-codex-3", "openai-codex-4"}
    assert {model["id"] for model in models if model["provider"] == provider} == {
        model["id"] for model in models if model["provider"] == "openai-codex"} | {model_id}
    missing = subprocess.run([CLI, "--no-session", "-p", "--model", "openai-codex-9/gpt-6.1-sol", "unknown"],
                             cwd=auth.parent, env=env, capture_output=True, timeout=8)
    assert missing.returncode == 1 and missing.stderr == b"Unknown model openai-codex-9/gpt-6.1-sol\n"

    before_login = {k: v for k, v in load_auth(auth).items() if k != provider}
    with tty(["--no-session"], env) as (proc, fd):
        read_until(fd, f"{provider}/{model_id}".encode())
        os.write(fd, b"/model gpt-6.1-sol\r")
        menu = read_until(fd, b"openai-codex-2/gpt-6.1-sol")
        assert b"Select model" in menu and b"openai-codex/gpt-6.1-sol" in menu
        os.write(fd, b"\x1b[27u/model openai-codex-2\r")
        read_until(fd, b"GPT-6.2 Sol (#2)")
        os.write(fd, b"\x1b[27u/login openai-codex-2\r")
        authorization(fd, server, "fixture-extra-tui")
        os.write(fd, b"fixture-extra-tui\r")
        read_until(fd, b"Signed in to ChatGPT Codex #2")
        assert load_auth(auth)[provider]["access"] == bearer("login")
        os.write(fd, b"/logout openai-codex-2\r")
        read_until(fd, b"Signed out of ChatGPT Codex #2")
        os.write(fd, b"\x1b[27u\x04")
        read_until(fd, b"\x1b[?1049l")
        assert proc.wait(5) == 0
    assert load_auth(auth) == before_login
    with tty(["--login", provider], env) as (proc, fd):
        authorization(fd, server, "fixture-extra-cli")
        os.write(fd, b"fixture-extra-cli\r")
        read_until(fd, b"Signed in to ChatGPT Codex #2")
        assert proc.wait(5) == 0
    assert load_auth(auth)[provider]["access"] == bearer("login")
    subprocess.run([CLI, "--logout", provider], env=env, timeout=5, check=True, capture_output=True)
    assert load_auth(auth) == before_login
    print("Extra Codex account passed print, JSON, RPC, and TUI model selection with isolated login and refresh.",
          flush=True)


def main():
    if sys.platform == "linux" and os.access("/usr/bin/xdg-open", os.X_OK):
        browser_cancel_check()
    with tempfile.TemporaryDirectory(prefix="leanpi-oauth-", dir="/tmp") as temporary:
        with http.server.ThreadingHTTPServer(("127.0.0.1", 0), Mock) as server:
            server.directory = Path(temporary)
            server.guard = threading.Lock()
            server.challenges, server.refreshes, server.requests = {}, [], []
            server.refresh_started, server.finish_refresh = threading.Event(), threading.Event()
            threading.Thread(target=server.serve_forever, daemon=True).start()
            env = {
                **os.environ, "PI_CODING_AGENT_DIR": temporary, "HOME": temporary, "MULTI_SUB": "",
                "LEANPI_TEST_OAUTH_PORT": str(server.server_port), "LEANPI_TEST_PORT": str(server.server_port),
                "NO_PROXY": "127.0.0.1", "no_proxy": "127.0.0.1",
            }
            auth = server.directory / "auth.json"
            try:
                login_checks(auth, env, server)
                refresh_checks(auth, env, server)
                logout_permission_check(auth, env)
                extra_account_checks(auth, env, server)
                assert not server.challenges
            finally:
                server.shutdown()


if __name__ == "__main__":
    main()
