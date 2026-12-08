"""Local HTTP fixtures and PTY checks for the compiled executables."""

import base64
from contextlib import contextmanager
import fcntl
import http.server
import json
import os
from pathlib import Path
import pty
import runpy
import select
import signal
import struct
import subprocess
import sys
import tempfile
import termios
import threading
import time

BIN = Path("SRC/LEAN/.lake/build/bin").resolve()
SSE = Path("SRC/LEAN/testdata/codex.sse").read_bytes()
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
            messages = body["messages"]
            assert messages[0]["role"] in ("system", "developer")
            last_user = next(message["content"] for message in reversed(messages) if message["role"] == "user")
            if isinstance(last_user, list):
                last_user = last_user[0]["text"]
            if last_user.startswith("<conversation>"):
                assert not body.get("tools")
                if "hold summary fixture" in last_user:
                    time.sleep(2)
                if "retry summaries" in last_user and not getattr(self.server, "retried_summary", False):
                    self.server.retried_summary = True
                    self.headers_for(503, 0)
                    return
                deltas, reason = [{"content": "fixture summary"}], "stop"
            elif last_user.startswith("resume"):
                assert any(message["role"] == "tool" and message["content"] == "after\n" for message in messages)
                deltas, reason = [{"content": "Resumed fixture"}], "stop"
            elif last_user == "signal retry fixture" or (
                    last_user == "retry fixture" and not getattr(self.server, "retried", False)):
                self.server.retried = True
                self.headers_for(503, 0)
                return
            elif last_user in ("slow fixture", "hold session fixture"):
                time.sleep(1 if last_user == "hold session fixture" else 0.35)
                deltas, reason = [{"content": "Finished fixture"}], "stop"
            elif last_user in ("extension allow", "extension block"):
                blocked = last_user.endswith("block")
                assert any(t["function"]["name"] == "fixture_echo" for t in body["tools"])
                if messages[-1]["role"] == "tool":
                    content = messages[-1]["content"]
                    guarded = blocked or "tool_call failed" in content
                    assert ("blocked by extension" if blocked else "extension tool ran") in content or guarded, content
                    # Like Pi, tool_result hooks run only for calls that were not blocked.
                    assert ("after extension tool" in content) != guarded, content
                    deltas, reason = [{"content": "Extension fixture passed"}], "stop"
                else:
                    deltas = [{"tool_calls": [{"index": 0, "id": "ext-1", "type": "function",
                                               "function": {"name": "fixture_echo",
                                                            "arguments": json.dumps({"block": blocked})}}]}]
                    reason = "tool_calls"
            elif last_user == "powerline fixture":
                deltas, reason = [{"content": "Powerline fixture passed"}], "stop"
            elif last_user != "check compatibility":
                deltas, reason = [{"content": "Finished fixture"}], "stop"
            elif len(messages) == 2:
                read_tool = next(tool for tool in body["tools"] if tool["function"]["name"] == "read")
                assert read_tool["function"]["parameters"]["required"] == ["path"]
                deltas = [{"tool_calls": [{"index": 0, "id": "read-1", "type": "function",
                                           "function": {"name": "read", "arguments": '{"path":'}}]},
                          {"tool_calls": [{"index": 0, "function": {"arguments": '"demo.txt"}'}}]}]
                reason = "tool_calls"
            else:
                assert json.loads(messages[2]["tool_calls"][0]["function"]["arguments"]) == args
                assert messages[3] == {"role": "tool", "tool_call_id": "read-1", "content": "after\n"}
                deltas = [{"content": "Compatibility passed"}]
                reason = "stop"
            events = [{"id": "completion-fixture", "object": "chat.completion.chunk",
                       "created": 0, "model": "wire-fixture",
                       "choices": [{"index": 0, "delta": delta}]} for delta in deltas]
            usage = {"prompt_tokens": 5, "completion_tokens": 4, "total_tokens": 9}
            if last_user == "powerline fixture":
                usage = {"prompt_tokens": 1200, "completion_tokens": 40, "total_tokens": 1240,
                         "prompt_tokens_details": {"cached_tokens": 200}}
            events += [
                {"choices": [{"index": 0, "delta": {}, "finish_reason": reason}]},
                {"choices": [], "usage": usage},
            ]
        frames = [("data: " + json.dumps(event) + "\n\n").encode() for event in events]
        if not anthropic:
            frames.append(b"data: [DONE]\n\n")
        self.headers_for(200, sum(map(len, frames)), "text/event-stream")
        try:
            for frame in frames:
                if not anthropic:
                    # Let both readers observe each provider snapshot before the next chunk changes it.
                    time.sleep(0.025)
                self.wfile.write(frame)
        except (BrokenPipeError, ConnectionResetError):
            pass  # The abort tests can close a streamed response between frames.

    def do_POST(self):
        if self.path in ("/v1/messages", "/chat/completions"):
            self.check_compatible_provider()
            return
        if self.path == "/responses":
            assert self.headers.get("authorization") == "Bearer leanpi-fixture-key"
            body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
            assert body["model"] == "gpt-5.6-luna" and body["reasoning"]["effort"] == "medium"
            assert "text" not in body and body["input"][0]["content"][0]["text"] == "responses compatibility"
            self.send_sse(reply_sse(" Responses compatibility passed"))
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
        if body["instructions"].startswith("Summarize the conversation."):
            assert "tools" not in body and "<conversation>" in body["input"][0]["content"][0]["text"]
            self.send_sse(reply_sse(" summary checkpoint"))
            return
        assert body["store"] is False and body["stream"] is True
        prompts = [entry["content"][0]["text"] for entry in body["input"] if entry.get("role") == "user"]
        prompt = prompts[0]
        if prompt.startswith('<skill name="fixture-manual" '):
            instructions = body["instructions"]
            assert instructions.startswith("Fixture trusted resource system")
            assert [tool["name"] for tool in body["tools"]] == ["read"]
            assert "<name>fixture-visible</name>" in instructions and "Find &lt;fixtures&gt;." in instructions
            assert "fixture-manual" not in instructions and "Fixture skill instructions" not in instructions
            assert prompt.startswith('<skill name="fixture-manual" location="')
            assert "/.pi/skills/fixture-manual/SKILL.md\">\nReferences are relative to " in prompt
            assert prompt.endswith("\n\nFixture skill instructions.\n</skill>\n\ninspect demo.txt")
            if len(prompts) == 1:
                self.send_sse(reply_sse(" skill received"))
            else:
                assert prompts == [prompt, "Review API shape. Remaining: edge cases. Missing: default."]
                self.send_sse(reply_sse(" template received"))
            return
        assert body["instructions"].startswith("You are a coding assistant running inside pi") or (
            "Fixture system prompt" in body["instructions"]
        )
        assert [tool["name"] for tool in body["tools"]] == ["read", "bash", "edit", "write"]
        if "summary checkpoint" in prompt and any(e.get("output") == "auto tool data\n" for e in body["input"]):
            assert any(e.get("type") == "function_call" and e.get("name") == "read" for e in body["input"])
            self.send_sse(reply_sse(" auto tool done"))
            return
        if prompt == "interactive tools" or prompts[-1] in ("branch answer", "auto first", "auto next", "auto tool turn"):
            return self.interactive_response(body, prompts)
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

    def send_sse(self, body):
        self.headers_for(200, len(body), "text/event-stream")
        self.wfile.write(body)

    def interactive_response(self, body, prompts):
        assert "Fixture interactive instructions" in body["instructions"]
        last = prompts[-1]
        if last == "branch answer":
            assert prompts == ["interactive tools", "branch answer"]
            assert not any(item.get("type") == "function_call_output" for item in body["input"])
            self.send_sse(reply_sse(" branch succeeded"))
            return
        if last == "auto first":
            self.send_sse(reply_sse(" auto first").replace(b'"total_tokens":21', b'"total_tokens":1300'))
            return
        if last == "auto next":
            assert prompts[-1] == "auto next" and any("summary checkpoint" in text for text in prompts[:-1])
            self.send_sse(reply_sse(" auto done"))
            return
        if last == "auto tool turn":
            self.send_sse(tool_sse("read", {"path": "demo.txt"}, {"input_tokens": 1300, "total_tokens": 1300}))
            return
        assert body["model"] == "gpt-6.1-sol" and body["reasoning"]["effort"] == "xhigh"
        tools = [
            ("read", {"path": "demo.txt"}, "original interactive text\n"),
            ("edit", {"path": "demo.txt", "edits": [{"oldText": "original interactive text", "newText": "edited interactive text"}]},
             "Successfully replaced 1 block(s) in demo.txt."),
            ("bash", {"command": "printf 'bash first line\\n'; sleep 0.9; printf 'bash final line\\n'"},
             "bash first line\nbash final line\n"),
        ]
        results = [entry for entry in body["input"] if entry.get("type") == "function_call_output"]
        for result, (name, _, output) in zip(results, tools):
            assert result == {"type": "function_call_output", "call_id": "call_" + name, "output": output}
        if len(results) < len(tools):
            name, args, _ = tools[len(results)]
            self.send_sse(tool_sse(name, args))
        elif last == "steer next":
            assert prompts == ["interactive tools", "steer next"]
            self.send_sse(reply_sse(" TUI tools complete"))
        else:
            assert prompts == ["interactive tools", "steer next", "follow up after tools"]
            self.send_sse(reply_sse(" TUI follow-up complete"))


def reply_sse(suffix):
    return SSE.replace(b"! \xf0\x9f\x91\x8b", suffix.encode())


def tool_sse(name, arguments, usage=None):
    item = {"type": "function_call", "name": name, "id": "fc_" + name, "call_id": "call_" + name}
    events = [
        {"type": "response.output_item.added", "output_index": 0,
         "item": {**item, "arguments": ""}},
        {"type": "response.function_call_arguments.delta", "output_index": 0,
         "delta": json.dumps(arguments)},
        {"type": "response.output_item.done", "output_index": 0,
         "item": {**item, "arguments": json.dumps(arguments)}},
        {"type": "response.completed", "response": {"status": "completed", **({"usage": usage} if usage else {})}},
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


@contextmanager
def interactive_terminal(args, cwd, env, columns=112, cli=None):
    Terminal = runpy.run_path("tests/tui.py")["Terminal"]
    master, slave = pty.openpty()
    try:
        tty = Terminal(master, slave)
        tty.resize(columns, 36)
        initial = termios.tcgetattr(slave)
        with subprocess.Popen([*(cli or [BIN / "leanpi"]), *args], cwd=cwd, env=env, stdin=slave, stdout=slave, stderr=slave) as child:
            try:
                yield tty
                tty.send("/quit\r")
                deadline = time.monotonic() + 5
                while child.poll() is None and time.monotonic() < deadline:
                    tty.read(0.05)
                assert child.poll() == 0, tty.capture()
                while tty.read(0):
                    pass
            finally:
                if child.poll() is None:
                    child.kill()
        assert termios.tcgetattr(slave) == initial
        for mode in (b"1049", b"2004", b"2026"):
            assert tty.raw.rfind(b"\x1b[?" + mode + b"l") > tty.raw.rfind(b"\x1b[?" + mode + b"h") >= 0
    finally:
        os.close(master)
        os.close(slave)


def read_entries(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def show_screen(title, frame, project):
    print(f"\n{title}", flush=True)
    print("\n".join(line.replace(str(project), "<fixture cwd>") for line in frame.splitlines() if line), flush=True)


def check_resource_commands(directory, env):
    project = Path(directory).resolve() / "resource-commands"
    pi = project / ".pi"
    for name, header, body in (
        ("fixture-manual", "description: Manual only\ndisable-model-invocation: true", "Fixture skill instructions."),
        ("fixture-visible", "description: Find <fixtures>.", "Visible instructions remain lazy."),
    ):
        skill = pi / "skills" / name / "SKILL.md"
        skill.parent.mkdir(parents=True)
        skill.write_text(f"---\nname: {name}\n{header}\n---\n{body}\n")
    (pi / "prompts").mkdir()
    (pi / "prompts" / "fixture-review.md").write_text(
        '---\ndescription: Review a fixture\nargument-hint: "<focus>"\n---\n'
        'Review $1. Remaining: ${@:2}. Missing: ${3:-default}.\n'
    )
    settings = pi / "settings.json"
    (pi / "SYSTEM.md").write_text("Fixture trusted resource system\n")
    settings.write_text('{"defaultTools":["read"]}')
    with interactive_terminal(["--no-session"], project, env, columns=220) as tty:
        tty.wait("Trust project folder to load its Pi resources?")
        tty.send("this session\r")
        tty.wait("Project resources loaded")
        tty.send("/trust\r")
        tty.wait("Trust project folder to load its Pi resources?")
        tty.send(b"\x1b")
        frame = tty.wait(lambda: "Trust project folder" not in tty.capture())
        assert "Project resources disabled" not in frame, "S25 Escape preserves the current session trust"
        tty.send("/skill:fix")
        tty.wait("/skill:fixture-manual")
        tty.send(b"\x15")
        settings.write_text('{"defaultTools":["read"],"enableSkillCommands":false}')
        tty.send("/reload\r")
        tty.wait("Configuration reloaded")
        tty.send("/skill:fix")
        editor = tty.wait("› /skill:fix")
        assert "/skill:fixture-manual" not in editor, editor
        tty.send(b"\x15")
        tty.send("/skill:fixture-manual inspect demo.txt\r")
        frame = tty.wait("Hi skill received")
        assert "Fixture skill instructions." in frame and "inspect demo.txt" in frame, frame
        show_screen("Real TUI expanded /skill:fixture-manual", frame, project)

        tty.send("/fixture-rev")
        tty.wait("/fixture-review <focus>  Review a fixture")
        tty.send(b'\t"API shape" "edge cases"\r')
        frame = tty.wait("Hi template received")
        assert "Review API shape. Remaining: edge cases. Missing: default." in frame, frame
        show_screen("Real TUI expanded /fixture-review", frame, project)


def check_interactive(directory, env):
    env = {key: value for key, value in env.items() if key != "LEANPI_TEST_TUI"}
    bin_dir = Path(directory) / "bin"
    bin_dir.mkdir()
    clipboard = Path(directory) / "clipboard.txt"
    pbcopy = bin_dir / "pbcopy"
    pbcopy.write_text('#!/bin/sh\ncat > "$LEANPI_FIXTURE_CLIPBOARD"\n')
    pbcopy.chmod(0o700)
    env["PATH"] = str(bin_dir) + os.pathsep + env.get("PATH", os.defpath)
    env["LEANPI_FIXTURE_CLIPBOARD"] = str(clipboard)
    project = Path(directory).resolve() / "interactive"
    (project / ".pi").mkdir(parents=True)
    (project / "AGENTS.md").write_text("Fixture interactive instructions\n")
    (project / "demo.txt").write_text("original interactive text\n")
    (project / ".pi" / "settings.json").write_text(json.dumps({
        "defaultProvider": "openai-codex", "defaultModel": "gpt-6.1-sol", "defaultThinkingLevel": "high",
    }))
    (Path(directory) / "trust.json").write_text(json.dumps({
        str(project): True, str(Path(directory).resolve() / "auto"): True,
    }))
    session_dir = Path(directory) / "sessions" / ("--" + str(project)[1:].replace("/", "-") + "--")
    with interactive_terminal([], project, env) as tty:
        tty.wait("thinking high")
        tty.send(b"\x1b[Z")
        tty.wait("thinking xhigh")
        tty.send("interactive tools\r")
        running = tty.wait("  bash first line")
        assert "Tool: bash · running" in running and "Tool: read · done demo.txt" in running, running
        tty.send("steer next\r")
        tty.wait("Steering message queued")
        tty.send(b"follow up after tools\x1b\r")
        tty.wait("Follow-up queued")
        tty.wait("Hi TUI follow-up complete")
        tty.send(b"\x0f")
        completed = tty.wait("+ edited interactive text")
        assert "Hi TUI tools complete" in completed and "Thinking · Plan" in completed, completed
        assert "  bash final line" in completed and "42 tokens" in completed, completed
        show_screen("Real TUI while bash is streaming", running, project)
        show_screen("Real TUI after tools and queued messages", completed, project)
        tty.send("/copy\r")
        tty.wait("Copied last assistant message")
        assert clipboard.read_text() == "Hi TUI follow-up complete"

        tty.send("/model\r")
        model_menu = tty.wait("Select model")
        show_screen("Real TUI model picker", model_menu, project)
        tty.send("openai-codex/gpt-6.1-sol\r")
        tty.wait(lambda: "Select model" not in tty.capture())
        tty.send(b"\x10")
        tty.wait("openai-codex/gpt-6.1-terra")
        tty.send("/model openai-codex/gpt-6.1-sol\r")
        tty.wait("openai-codex/gpt-6.1-sol")

        tty.send("/name Interactive fixture\r")
        tty.wait("Session renamed")
        tty.send("/new\r")
        tty.wait("Started a new session")
        tty.send("/resume\r")
        tty.wait("Resume session")
        tty.send("Interactive fixture\r")
        resumed = tty.wait("Resumed session")
        assert "Hi TUI follow-up complete" in resumed, resumed
        show_screen("Real TUI after resuming the first session", resumed, project)
        first = next(path for path in session_dir.glob("*.jsonl") if any(e.get("name") == "Interactive fixture" for e in read_entries(path)))
        subprocess.run([BIN / "leanpi-agent-tests", "parse", first], env=env, check=True, timeout=5)
        tty.send("/compact keep the tool results\r")
        compacted = tty.wait("Context compacted")
        assert "summary checkpoint" in compacted, compacted
        show_screen("Real TUI after manual compaction", compacted, project)

        # Navigate back to the original prompt and start a different branch.
        tty.send("/tree\r")
        tty.wait("Session tree")
        tty.send("User: interactive tools\r")
        tty.wait(lambda: "Session tree" not in tty.capture() and "Hi TUI follow-up complete" not in tty.capture())
        tty.send("branch answer\r")
        tty.wait("Hi branch succeeded")
        tty.send("/fork\r")
        tty.wait("Fork from prompt")
        tty.send("branch answer\r")
        forked = tty.wait("Forked to new session")
        assert "› branch answer" in forked and "Hi branch succeeded" not in forked, forked
        # Clear the restored editor text before the context manager sends /quit.
        tty.send(b"\x03")
        tty.wait(lambda: "› branch answer" not in tty.capture())

    entries = read_entries(first)
    branches = [read_entries(path) for path in session_dir.glob("*.jsonl") if path != first]
    assert len(branches) == 1 and branches[0][0].get("parentSession") == str(first)
    ids = {entry["id"] for entry in entries[1:]}
    assert entries[0]["version"] == 3 and entries[0]["cwd"] == str(project)
    assert all(e["parentId"] is None or e["parentId"] in ids for e in entries[1:])
    messages = [entry["message"] for entry in entries if entry["type"] == "message"]
    assert [m["toolName"] for m in messages if m["role"] == "toolResult"] == ["read", "edit", "bash"]
    assert [m["content"] for m in messages if m["role"] == "user"] == [
        "interactive tools", "steer next", "follow up after tools", "branch answer",
    ]
    assert any(m["role"] == "assistant" and m["usage"]["cost"]["total"] > 0 for m in messages)
    assert any(e.get("thinkingLevel") == "xhigh" for e in entries)
    compact = next(e for e in entries if e["type"] == "compaction")
    assert compact["firstKeptEntryId"] in ids and compact["tokensBefore"] > 0 and "summary checkpoint" in compact["summary"]
    with interactive_terminal(["--session", entries[0]["id"][:12]], project, env) as tty:
        tty.wait("Hi branch succeeded")
    # The original file is older than the fork. Continue opens the most recently modified session.
    with interactive_terminal(["-c"], project, env) as tty:
        tty.wait("› interactive tools")
    with interactive_terminal(["-r"], project, env) as tty:
        tty.wait("Resume session")
        tty.send("Interactive fixture\r")
        tty.wait("Hi branch succeeded")
    print("Real interactive sessions parsed (tools, queues, tree, fork, -c, -r, --session, terminal restoration)", flush=True)

    auto = Path(directory).resolve() / "auto"
    (auto / ".pi").mkdir(parents=True)
    (auto / "AGENTS.md").write_text("Fixture interactive instructions\n")
    (auto / "demo.txt").write_text("auto tool data\n")
    (auto / ".pi" / "settings.json").write_text(json.dumps({
        "compaction": {"reserveTokens": 800, "keepRecentTokens": 1},
    }))
    models_file = Path(directory) / "models.json"
    models_file.write_text(json.dumps({
        "providers": {"openai-codex": {"modelOverrides": {"gpt-6.1-sol": {"contextWindow": 2000}}}},
    }))
    with interactive_terminal([], auto, env) as tty:
        tty.wait("openai-codex/gpt-6.1-sol")
        tty.send("auto first\r")
        tty.wait("Hi auto first")
        tty.send("auto next\r")
        auto_screen = tty.wait("Hi auto done")
        assert "summary checkpoint" in auto_screen and "Context compacted" in auto_screen, auto_screen
        show_screen("Real TUI after automatic compaction", auto_screen, auto)
        tty.send("/new\r")
        tty.wait("Started a new session")
        tty.send("auto tool turn\r")
        screen = tty.wait("Hi auto tool done")
        assert "auto tool data" in screen and "summary checkpoint" in screen, screen
    auto_dir = Path(directory) / "sessions" / ("--" + str(auto)[1:].replace("/", "-") + "--")
    assert sorted(sum(e["type"] == "compaction" for e in read_entries(path)) for path in auto_dir.glob("*.jsonl")) == [1, 1]
    print("Auto-compaction ran before a prompt and between tool turns", flush=True)

    with interactive_terminal(["--no-session", "--model", "openai/gpt-5.6-luna"], auto, env) as tty:
        tty.wait("openai/gpt-5.6-luna")
        tty.send("responses compatibility\r")
        tty.wait("Hi Responses compatibility passed")

    (auto / "demo.txt").write_text("after\n")
    models_file.write_text(json.dumps({"providers": {"local-compat": {
        "baseUrl": f"http://127.0.0.1:{env['LEANPI_TEST_PORT']}", "api": "openai-completions",
        "apiKey": "$LEANPI_FIXTURE_CUSTOM_KEY", "models": [{"id": "wire-fixture"}],
    }}}))
    custom_env = {k: v for k, v in env.items() if k not in ("LEANPI_TEST_PORT", "OPENAI_API_KEY", "ANTHROPIC_API_KEY")}
    custom_env["LEANPI_FIXTURE_CUSTOM_KEY"] = "leanpi-fixture-key"
    with interactive_terminal(["--no-session", "--model", "local-compat/wire-fixture"], auto, custom_env) as tty:
        tty.wait("local-compat/wire-fixture")
        tty.send("/model\r")
        custom = tty.wait("Select model")
        assert "› local-compat/wire-fixture" in custom and "openai-codex/" not in custom, custom
        tty.send("\r")
        tty.wait(lambda: "Select model" not in tty.capture())
        tty.send("check compatibility\r")
        tty.wait("Compatibility passed")
    print("Registry OpenAI Responses transport and custom models.json endpoint passed", flush=True)
    check_resource_commands(directory, env)


def run_mock(interactive=False):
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
                **{key: value for key, value in os.environ.items() if key != "LEANPI_TEST_OAUTH_PORT"},
                "PI_CODING_AGENT_DIR": directory,
                "HOME": directory,
                "LEANPI_TEST_PORT": port,
                "LEANPI_FIXTURE_VALUE": "value",
                "NO_PROXY": "127.0.0.1",
                "no_proxy": "127.0.0.1",
            }
            try:
                if interactive:
                    check_interactive(directory, env)
                    assert auth.read_text(encoding="utf-8") == fixture and auth.stat().st_mtime_ns == initial_mtime
                    return
                subprocess.run([BIN / "leanpi-tests", port], cwd=Path("SRC/LEAN"), env=env, check=True, timeout=15)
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
                (Path(directory) / "trust.json").write_text(json.dumps({str(project): True}))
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
    interactive = sys.argv[1:] == ["--interactive"]
    if not interactive:
        check_live_agent_guard()
    run_mock(interactive)
    if not interactive and os.environ.get("LEANPI_LIVE") == "1":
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
