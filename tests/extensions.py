"""Exercise one compiled extension through LeanPi's mode entry points."""

from pathlib import Path
import runpy
import subprocess


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = [ROOT / ".lake/build/bin/leanpi-agent-tests", "extension"]
rpc_tests = runpy.run_path(str(ROOT / "tests/rpc.py"))
mock_tests = runpy.run_path(str(ROOT / "tests/mock.py"))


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
        print("Compiled extension commands, tools and hooks passed in print, JSON, RPC and the TUI")
