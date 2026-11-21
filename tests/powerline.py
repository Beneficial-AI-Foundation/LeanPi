"""Check the compiled Powerline footer. --oracle also runs the installed Pi in a sandbox."""

from contextlib import contextmanager
import json
import os
from pathlib import Path
import pty
import re
import runpy
import shutil
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[1]
rpc = runpy.run_path(str(ROOT / "tests/rpc.py"))
Terminal = runpy.run_path(str(ROOT / "tests/tui.py"))["Terminal"]
project_model = rpc["MODEL"]
package_name = "pi-powerline-footer"
source = "npm:" + package_name + "@0.19.1"
model = "Footer Fixture"
prompt = "powerline fixture"
response = "Powerline fixture passed"
# Pi emits relative cursor movement while LeanPi emits absolute movement.
# Match the printed footer independently of the cursor protocol.
csi = r"\x1b\[[0-?]*[ -/]*[@-~]"
ansi = re.compile(csi)
sgr = r"\x1b\[[0-9;]*m"
bar = re.compile(r" " + sgr + model + r"(?:[^\r\n\x1b]|" + sgr + r")*?\$0\.02(?:" + sgr + r")* ")
columns = 120


@contextmanager
def terminal(cli, project, env, quit_key="/quit\r"):
    master, slave = pty.openpty()
    try:
        tty = Terminal(master, slave)
        tty.resize(columns, 30)
        with subprocess.Popen([*cli, "--no-session", *project_model], cwd=project, env=env,
                              stdin=slave, stdout=slave, stderr=slave) as child:
            try:
                yield tty
                tty.send(quit_key)
                deadline = time.monotonic() + 5
                while child.poll() is None and time.monotonic() < deadline:
                    tty.read(0.05)
                assert child.poll() == 0, tty.raw[-4000:]
            finally:
                if child.poll() is None:
                    child.kill()
    finally:
        os.close(master)
        os.close(slave)


def git_fixture(project, env):
    def git(*args):
        subprocess.run(["git", *args], cwd=project, env=env, check=True, capture_output=True)

    git("init", "-b", "footer-fixture")
    (project / "stage.txt").write_text("original\n")
    (project / "dirty.txt").write_text("original\n")
    git("add", "stage.txt", "dirty.txt")
    git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
        "-c", "commit.gpgsign=false", "commit", "-m", "footer fixture")
    (project / "stage.txt").write_text("staged\n")
    git("add", "stage.txt")
    (project / "dirty.txt").write_text("unstaged\n")
    (project / "untracked.txt").write_text("untracked\n")
    (project / "demo.txt").unlink()


def install_package(agent, oracle):
    root = agent / "npm" / "node_modules" / package_name
    if oracle:
        installed = Path.home() / ".pi" / "agent" / "npm" / "node_modules" / package_name
        shutil.copytree(installed, root, ignore=shutil.ignore_patterns("node_modules"))
        assert json.loads((root / "package.json").read_text())["version"] == "0.19.1"
    else:
        root.mkdir(parents=True)
        (root / "package.json").write_text(json.dumps({"pi": {"extensions": ["./index.ts"]}}))
        (root / "index.ts").write_text("throw new Error('LeanPi must use the compiled extension');\n")


def pi_oracle(project, env, port):
    real_agent = str(Path.home() / ".pi" / "agent")
    profile = (f'(version 1)(allow default)(deny network*)'
               f'(allow network-outbound (remote ip "localhost:{port}"))'
               f'(deny file-read* file-write* (subpath {json.dumps(real_agent)}))')
    sandbox = ["/usr/bin/sandbox-exec", "-p", profile]
    version = subprocess.run([*sandbox, str(rpc["PI"]), "--offline", "--version"],
                             check=True, text=True, capture_output=True, env=env, cwd=project)
    assert version.stdout.strip() == "1.5.2", version.stdout
    return [*sandbox, str(rpc["PI"]), "--offline", "--no-skills", "--no-prompt-templates", "--no-themes"]


def capture_bar(cli, project, env, quit_key="/quit\r"):
    with terminal(cli, project, env, quit_key) as tty:
        def wait_raw(predicate):
            deadline = time.monotonic() + 6
            while not predicate():
                assert tty.read(max(0, deadline - time.monotonic())), tty.raw[-7000:].decode(errors="replace")

        wait_raw(lambda: b"think:off" in tty.raw)
        tty.send(prompt + "\r")
        wait_raw(lambda: response.encode() in tty.raw and bar.search(tty.raw.decode(errors="replace")) is not None)
        row = list(bar.finditer(tty.raw.decode(errors="replace")))[-1].group()
        colors = tuple(re.search(r"(\x1b\[38;2;[\d;]+m)" + label, row)[1]
                       for label in (model, "dir project"))
        return ansi.sub("", row), colors


def check_commands(project, env, settings_path, config):
    fixture = [ROOT / ".lake/build/bin/leanpi-agent-tests", "extension"]
    with terminal(fixture, project, env) as tty:
        tty.wait("think:off")
        tty.send("/example notice\r")
        screen = tty.wait("status · Example status")
        rows = screen.splitlines()
        primary = next(i for i, row in enumerate(rows) if "status · Example status" in row)
        editor = next(i for i, row in enumerate(rows) if row.startswith("›"))
        assert primary < editor and rows[primary].endswith("status · Example status"), screen
        assert len(rows[primary]) == columns - 1, screen
        assert any(row.strip() == "Example status" for row in rows[editor + 1:]), screen
        tty.send("/example clear\r")
        assert "Example status" not in tty.wait("Extension received clear")
        tty.send("/powerline placement toggle\r")
        screen = tty.wait("Powerline placement set to: below")
        rows = screen.splitlines()
        assert next(i for i, row in enumerate(rows) if row.startswith("›")) < next(
            i for i, row in enumerate(rows) if "think:off" in row), screen
        tty.send("/powerline placement above\r")
        tty.wait("Powerline placement set to: above")
        tty.send("/powerline minimal\r")
        tty.wait("Preset set to: minimal")
        tty.send("/powerline\r")
        screen = tty.wait("Powerline disabled")
        assert "local-compat/wire-fixture" in screen and "dir project" not in screen, screen
        tty.send("/powerline\r")
        screen = tty.wait("Powerline enabled")
        assert "dir project" in screen and "local-compat/wire-fixture" not in screen, screen
    assert json.loads(settings_path.read_text()) == {
        **config, "powerline": {**config["powerline"], "preset": "minimal", "placement": "above"}}


def main(oracle):
    with rpc["fixture"]() as (_, project, env, port):
        env = {**env, "TERM": "xterm-256color", "POWERLINE_NERD_FONTS": "0", "COLORTERM": "truecolor"}
        agent = Path(env["PI_CODING_AGENT_DIR"])
        settings_path = agent / "settings.json"
        base = {"theme": "dark", "defaultProjectTrust": "never", "powerline": {"welcome": False},
                "unrelated": {"keep": ["this", 42]}}
        models_path = agent / "models.json"
        models = json.loads(models_path.read_text())
        models["providers"]["local-compat"]["models"][0].update(
            name=model, contextWindow=128000, cost={"input": 20, "output": 50, "cacheRead": 5, "cacheWrite": 0})
        models_path.write_text(json.dumps(models))
        git_fixture(project, env)
        install_package(agent, oracle)
        for packages in ([], [{"source": source, "extensions": []}],
                         [{"source": source, "extensions": ["-index.ts"]}],
                         [{"source": source, "autoload": False}]):
            settings_path.write_text(json.dumps({**base, "packages": packages}))
            with terminal(rpc["LEAN"], project, env) as tty:
                screen = tty.wait("local-compat/wire-fixture")
                assert "think:" not in screen and "dir project" not in screen, screen

        config = {**base, "packages": [{"source": source, "extensions": ["+index.ts"]}]}
        settings_path.write_text(json.dumps(config))
        listed = subprocess.run([*rpc["LEAN"], "list"], cwd=project, env=env, check=True, capture_output=True, text=True)
        assert "extensions: index.ts (compiled into LeanPi)" in listed.stdout, listed.stdout
        lean = capture_bar(rpc["LEAN"], project, env)
        expected = (" Footer Fixture | think:off | dir project | ⎇ footer-fixture *1 +1 ?1 | "
                    "◫ 1.2k/128k (1.0%) AC | cache in: 200 | $0.02 ")
        expected_colors = ("\x1b[38;2;215;135;175m", "\x1b[38;2;0;175;175m")
        assert lean == (expected, expected_colors), lean
        if oracle:
            pi = capture_bar(pi_oracle(project, env, port), project, env, "\x04")
            assert pi == lean, (pi, lean)
            print(f"Pi 1.5.2 = LeanPi ({columns}×30): {pi[0].strip()}")
            print("Matching foreground RGB: model 215,135,175; path 0,175,175")
        else:
            print("Powerline default row and model/path colours passed")

        config["powerline"]["customItems"] = {
            "example": {"statusKey": "example-status", "prefix": "status", "position": "right",
                        "excludeFromExtensionStatuses": False}}
        settings_path.write_text(json.dumps(config))
        check_commands(project, env, settings_path, config)
        print("Powerline package filters, status rows, placement, toggle and preset persistence passed")


if __name__ == "__main__":
    main(sys.argv[1:] == ["--oracle"])
