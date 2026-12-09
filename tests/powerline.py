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
editor_marker = "powerline editor marker"
notification = "[Powerline fixture notice]"
fixture = [ROOT / "SRC/LEAN/.lake/build/bin/leanpi-agent-tests", "extension"]

# Both fullscreen renderers repaint entire rows with CUP followed by EL.
paint = re.compile(r"\x1b\[(\d+);1H\x1b\[2K(.*?)(?=\x1b\[\d+;\d+H|\x1b\[\?25[hl]|\Z)", re.S)
ansi = re.compile(r"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07\x1b]*(?:\x07|\x1b\\))")


@contextmanager
def terminal(cli, project, env, width=120, quit_key="/quit\r"):
    master, slave = pty.openpty()
    try:
        tty = Terminal(master, slave)
        tty.resize(width, 30)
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
    return [*sandbox, str(rpc["PI"]), "--offline", "--tui-mode", "fullscreen",
            "--no-skills", "--no-prompt-templates", "--no-themes"]


def screen_rows(tty):
    rows = {}
    for frame in tty.raw.decode(errors="replace").split("\x1b[?2026l")[:-1]:
        if "\x1b[2J" in frame:
            rows.clear()
        rows.update((int(row), value) for row, value in paint.findall(frame))
    return [value for _, value in sorted(rows.items())]


def capture_bar(cli, project, env, width, quit_key="/quit\r", statuses=False):
    with terminal(cli, project, env, width, quit_key) as tty:
        def wait_screen(*markers):
            deadline = time.monotonic() + 6
            while True:
                raw = screen_rows(tty)
                screen = [ansi.sub("", line).rstrip() for line in raw]
                if all(any(marker in line for line in screen) for marker in markers):
                    return raw, screen
                assert tty.read(max(0, deadline - time.monotonic())), "\n".join(screen)

        wait_screen("think:off")
        tty.send(prompt + "\r")
        wait_screen(response, "$0.02")
        if statuses:
            tty.send("/example notice\r")
            wait_screen(notification, "Example status", "Secondary fixture")
        tty.send(editor_marker)
        raw, screen = wait_screen(editor_marker)
        editor = next(i for i, line in enumerate(screen) if editor_marker in line)
        markers = (model, "think:off", "dir project", "footer-fixture", "◫ 1.2k/128k", "cache in:", "$0.02",
                   "Example status", "Secondary fixture", notification)
        bar = [i for i, line in enumerate(screen) if any(marker in line for marker in markers)]
        colors = tuple(next(match[1] for i in bar
                            if (match := re.search(r"(\x1b\[38;2;[\d;]+m)" + label, raw[i])))
                       for label in (model, "dir project"))
        above = [screen[i] for i in bar if i < editor]
        below = [screen[i] for i in bar if i > editor]
        tty.send("\x15")
        return (above, below), colors


def write_status_fixture(agent):
    path = agent / "powerline-fixture.ts"
    path.write_text('''export default function (pi) {
  pi.registerCommand("example", {
    handler: async (_args, ctx) => {
      ctx.ui.setStatus("example-status", "Example status · ");
      ctx.ui.setStatus("example-secondary", "Secondary fixture");
      ctx.ui.setStatus("example-notice", "[Powerline fixture notice]");
    },
  });
}
''')
    return path


def check_commands(project, env, settings_path, config):
    settings_path.write_text(json.dumps(config))
    with terminal(fixture, project, env, width=200) as tty:
        tty.wait("think:off")
        tty.send("/example notice\r")
        screen = tty.wait("side · Secondary fixture")
        rows = screen.splitlines()
        primary = next(i for i, row in enumerate(rows) if "status · Example status" in row)
        editor = next(i for i, row in enumerate(rows) if row.startswith("›"))
        assert primary < editor and rows[primary].endswith(
            "status · Example status | Example status | side · Secondary fixture"), screen
        assert rows[primary - 1].strip() == notification, screen
        tty.send("/example clear\r")
        screen = tty.wait("Extension received clear")
        assert not any(marker in screen for marker in ("Example status", "Secondary fixture", notification)), screen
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


def check_placement_preserves_preset(project, env, settings_path, config):
    settings_path.write_text(json.dumps(config))
    with terminal(rpc["LEAN"], project, env) as tty:
        tty.wait("think:off")
        newer = {**config, "powerline": "nerd"}
        settings_path.write_text(json.dumps(newer))
        tty.send("/powerline placement below\r")
        tty.wait("Powerline placement set to: below")
        saved = json.loads(settings_path.read_text())
        assert saved == {**newer, "powerline": {"preset": "nerd", "placement": "below"}}, saved


def check_reload_refreshes_usage(project, env, settings_path, config):
    settings_path.write_text(json.dumps({**config, "packages": []}))
    with terminal(rpc["LEAN"], project, env, width=200) as tty:
        tty.wait("local-compat/wire-fixture")
        tty.send(prompt + "\r")
        tty.wait(lambda: "1240 tokens" in tty.capture() and "Working · Esc to abort" not in tty.capture())
        settings_path.write_text(json.dumps({**config, "compaction": {"enabled": False}}))
        tty.send("/reload\r")
        screen = tty.wait("Configuration reloaded")
        assert "◫ 1.2k/128k (1.0%) | cache in: 200 | $0.02" in screen, screen


def check_session_status_reset(project, env, settings_path, config):
    settings_path.write_text(json.dumps(config))
    with terminal(fixture, project, env, width=200) as tty:
        tty.wait("think:off")
        tty.send("/example notice\r")
        tty.wait(notification)
        tty.send("/tree\r")
        tty.wait("Session tree")
        tty.send("\r")
        assert notification in tty.wait(lambda: "Session tree" not in tty.capture())
        for command, message in (("/new", "Started a new session"), ("/reload", "Configuration reloaded")):
            tty.send(command + "\r")
            screen = tty.wait(message)
            assert not any(marker in screen for marker in ("Example status", "Secondary fixture", notification)), screen
            if command == "/new":
                tty.send("/example notice\r")
                tty.wait(notification)


def check_background_status(project, env, settings_path, config):
    settings_path.write_text(json.dumps(config))
    signals = settings_path.parent / "status-fixture"
    current, stale = signals / "current", signals / "stale"
    current.mkdir(parents=True)
    stale.mkdir()

    def delivered(path):
        deadline = time.monotonic() + 6
        while not path.exists():
            assert time.monotonic() < deadline, f"Missing status fixture receipt {path.name}"
            time.sleep(0.02)

    with terminal(fixture, project, {**env, "LEANPI_STATUS_FIXTURE_DIR": str(signals)}, width=200) as tty:
        tty.wait("think:off")
        tty.send("/example background current\r")
        tty.wait("Extension received background current")
        (current / "publish").touch()
        tty.wait("Deferred fixture current")
        (current / "clear").touch()
        tty.wait(lambda: "Deferred fixture current" not in tty.capture())

        tty.send("/example background stale\r")
        tty.wait("Extension received background stale")
        tty.send("/new\r")
        tty.wait("Started a new session")
        (stale / "publish").touch()
        delivered(stale / "published")
        tty.send("/name\r")
        assert "Deferred fixture stale" not in tty.wait("Session has no name")
        tty.send("/example notice\r")
        tty.wait("Example status")
        (stale / "clear").touch()
        delivered(stale / "cleared")
        tty.send("/name\r")
        assert "Example status" in tty.wait("Session has no name")


def check_new_recreates_powerline(project, env, settings_path, config):
    footers = []
    for remove_package in (True, False):
        settings_path.write_text(json.dumps(config))
        with terminal(rpc["LEAN"], project, env) as tty:
            tty.wait("think:off")
            if remove_package:
                settings_path.write_text(json.dumps({**config, "packages": []}))
            else:
                tty.send("/powerline\r")
                tty.wait("Powerline disabled")
            tty.send("/tree\r")
            tty.wait("Session tree")
            tty.send("\r")
            screen = tty.wait(lambda: "Session tree" not in tty.capture())
            assert ("think:off" in screen) == remove_package, screen
            tty.send("/new\r")
            screen = tty.wait("Started a new session")
            footers.append(("think:off" in screen, "local-compat/wire-fixture" in screen))
    assert footers == [(False, True), (True, False)], footers


def check_new_preserves_editor_config(project, env, settings_path, config):
    settings_path.write_text(json.dumps({**config, "theme": "dark", "hideThinkingBlock": False}))
    with terminal([*rpc["LEAN"], "--use-theme", "light"], project, env) as tty:
        tty.wait("think:off")
        tty.send(b"\x14")  # Ctrl+T
        for after_new in (False, True):
            if after_new:
                tty.send("/new\r")
                tty.wait("Started a new session")
            tty.send("/settings\r")
            screen = tty.wait("Hide thinking")
            assert "Theme · light" in screen and "Hide thinking · yes" in screen, screen
            tty.send(b"\x1b")
            tty.wait(lambda: "Hide thinking" not in tty.capture())


def check_trust_resets_statuses(project, env, settings_path, config):
    settings_path.write_text(json.dumps(config))
    with terminal(fixture, project, env, width=200) as tty:
        tty.wait("think:off")
        tty.send("/example notice\r")
        tty.wait(notification)
        tty.send("/trust\r")
        tty.wait("Trust project folder to load its Pi resources?")
        tty.send("this session\r")
        screen = tty.wait("Project resources loaded")
        assert "think:off" in screen, screen
        assert not any(marker in screen for marker in ("Example status", "Secondary fixture", notification)), screen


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
        pi = pi_oracle(project, env, port) if oracle else None
        top = (" Footer Fixture | think:off | dir project | ⎇ footer-fixture *1 +1 ?1 | "
               "◫ 1.2k/128k (1.0%) AC")
        overflow = " cache in: 200 | $0.02"
        full = top + " |" + overflow
        expected_colors = ("\x1b[38;2;215;135;175m", "\x1b[38;2;0;175;175m")

        def compare(width, expected, statuses=False):
            cli = fixture if statuses else rpc["LEAN"]
            lean = capture_bar(cli, project, env, width, statuses=statuses)
            assert lean == (expected, expected_colors), lean
            if pi:
                actual = capture_bar(pi, project, env, width, "\x04", statuses)
                assert actual == lean, (actual, lean)
                print(f"Pi 1.5.2 = LeanPi ({width}×30)")
                for where, rows in zip(("above", "below"), actual[0]):
                    for row in rows:
                        print(f"  {where}: {row.strip()}")

        compare(120, ([full], []))
        compare(100, ([top], [overflow]))

        config["powerline"]["customItems"] = {
            "example-status": {"statusKey": "example-status", "prefix": "status", "position": "right",
                               "excludeFromExtensionStatuses": False},
            "example-secondary": {"statusKey": "example-secondary", "prefix": "side", "position": "secondary"}}
        settings_path.write_text(json.dumps(config))
        if pi:
            pi = [*pi, "--extension", str(write_status_fixture(agent))]
        with_status = full + " | status · Example status | Example status | side · Secondary fixture"
        compare(200, ([" " + notification, with_status], []), statuses=True)
        print("Powerline rows, overflow, statuses and model/path colours passed")
        check_commands(project, env, settings_path, config)
        print("Powerline package filters, status rows, placement, toggle and preset persistence passed")
        check_placement_preserves_preset(project, env, settings_path, config)
        check_reload_refreshes_usage(project, env, settings_path, config)
        check_session_status_reset(project, env, settings_path, config)
        check_background_status(project, env, settings_path, config)
        check_new_recreates_powerline(project, env, settings_path, config)
        check_new_preserves_editor_config(project, env, settings_path, config)
        check_trust_resets_statuses(project, env, settings_path, config)
        print("Powerline review regressions passed for preset writes, reload usage, session replacement, and status lifetime")


if __name__ == "__main__":
    main(sys.argv[1:] == ["--oracle"])
