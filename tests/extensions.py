"""Exercise one compiled extension through LeanPi's mode entry points."""

from pathlib import Path
import runpy
import subprocess


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = [ROOT / "SRC/LEAN/.lake/build/bin/leanpi-agent-tests", "extension"]
rpc_tests = runpy.run_path(str(ROOT / "tests/rpc.py"))
mock_tests = runpy.run_path(str(ROOT / "tests/mock.py"))


def check_throwing_agent_hooks(project, env):
    # S27: a later hook cannot erase an earlier rewrite or result or skip end events.
    args = ["--mode", "json", *rpc_tests["MODEL"], "--no-session", "/example allow"]
    result = subprocess.run([*FIXTURE, *args], cwd=project, env={**env, "LEANPI_THROWING_EXTENSION": "agent"},
                            capture_output=True, timeout=15)
    assert result.returncode == 0, result.stderr
    events = rpc_tests["records"](result.stdout)
    tool = next(event for event in events if event["type"] == "tool_execution_end")
    assert tool["result"]["content"] == [
        {"type": "text", "text": "extension tool ran"},
        {"type": "text", "text": "after extension tool"},
    ], tool
    assert [event["type"] for event in events if event["type"] in ("agent_end", "agent_settled")] == [
        "agent_end", "agent_settled",
    ]
    for hook in ["input", "tool_result", "agent_end"]:
        assert f"throwing fixture {hook}".encode() in result.stderr, result.stderr


def check_throwing_guard(project, env):
    # S29: like Pi, a tool_call guard that throws blocks the tool.
    args = ["--mode", "json", *rpc_tests["MODEL"], "--no-session", "/example allow"]
    result = subprocess.run([*FIXTURE, *args], cwd=project, env={**env, "LEANPI_THROWING_EXTENSION": "guard"},
                            capture_output=True, timeout=15)
    assert result.returncode == 0, result.stderr
    tool = next(e for e in rpc_tests["records"](result.stdout) if e["type"] == "tool_execution_end")
    texts = [c["text"] for c in tool["result"]["content"]]
    assert tool["isError"] and "extension tool ran" not in texts, tool
    assert any("tool call fixture error" in text for text in texts), tool
    assert "after extension tool" not in texts, tool  # S31: blocked calls skip tool_result hooks


def check_throwing_switch_hook(root, project, env):
    # S28: a failed resume hook must leave a usable session in its own storage directory.
    target = root / "extension-switch" / "target.jsonl"
    rpc_tests["seed_session"](target, project, "switch fixture")
    with rpc_tests["Rpc"]().open(FIXTURE, project, {**env, "LEANPI_THROWING_EXTENSION": "switch"},
                                 stderr=b"resume fixture error") as rpc:
        rpc.call("switch_session", sessionPath=str(target))
        assert rpc.call("get_state")["sessionFile"] == str(target)
        rpc.call("new_session")
        assert Path(rpc.call("get_state")["sessionFile"]).parent == target.parent


if __name__ == "__main__":
    with rpc_tests["fixture"]() as (root, project, env, _):
        model = rpc_tests["MODEL"]
        trace = root / "extension-trace"
        env["LEANPI_EXTENSION_TRACE"] = str(trace)
        result = subprocess.run([*FIXTURE, "-p", "--no-session", *model, "/example allow"],
                                cwd=project, env=env, capture_output=True, text=True, timeout=15)
        assert result.returncode == 0 and not result.stderr, result.stderr
        assert result.stdout.splitlines() == ["Extension received allow", "Extension fixture passed"]
        assert trace.read_text().splitlines() == ["startup", "agent_end"]

        events = rpc_tests["one_shot"](FIXTURE, project, env, "--no-session", "/example block")
        assert next(event for event in events if event["type"] == "extension_ui_request")["message"] == "Extension received block"
        result = next(event for event in events if event["type"] == "tool_execution_end")
        assert result["isError"] and "blocked by extension" in result["result"]["content"][0]["text"], result

        with rpc_tests["Rpc"]().open(FIXTURE, project, env, "--no-session") as rpc:
            assert rpc.call("get_commands")["commands"] == [
                {"name": "example", "description": "Show a message or submit a fixture prompt", "source": "extension"}
            ]
            request = rpc.send("prompt", message="/example notice")
            notice = rpc.read()
            assert notice["method"] == "notify" and notice["message"] == "Extension received notice", notice
            assert rpc.response(request) == {"disposition": "handled"}
            request = rpc.send("prompt", message="/example allow")
            events = rpc.until(lambda record: record["type"] == "agent_settled")
            assert next(record for record in events if record.get("id") == request)["success"]
            result = next(record for record in events if record["type"] == "tool_execution_end")
            assert not result["isError"] and result["result"]["content"] == [
                {"type": "text", "text": "extension tool ran"},
                {"type": "text", "text": "after extension tool"},
            ], result
            rpc.call("new_session")

        with mock_tests["interactive_terminal"](["--no-session", *model], project, env, cli=FIXTURE) as tty:
            tty.wait("wire-fixture")
            tty.send("/example notice\r")
            tty.wait("Extension received notice")
            tty.send("/reload\r")
            tty.wait("Configuration reloaded")
            tty.send("/example allow\r")
            tty.wait("Extension fixture passed")

        assert trace.read_text().splitlines() == [
            "startup", "agent_end", "startup", "agent_end", "startup", "agent_end", "new",
            "startup", "reload", "agent_end",
        ]
        check_throwing_agent_hooks(project, env)
        check_throwing_guard(project, env)
        check_throwing_switch_hook(root, project, env)
        print("Compiled extension commands, tools and hooks passed in print, JSON, RPC and the TUI")
