"""Drive the scripted LeanPi UI in a PTY, including its terminal lifecycle."""

import fcntl
import json
import os
from pathlib import Path
import pty
import re
import select
import signal
import struct
import subprocess
import tempfile
import termios
import time
import unicodedata

BIN = Path("SRC/LEAN/.lake/build/bin/leanpi").resolve()
CONTROL = re.compile(r"\x1b(?:\[([0-?]*)([ -/]*)?([@-~])|\][^\x07]*?\x07)")
SYNC_END = b"\x1b[?2026l"


def screen(raw, columns, rows):
    text = raw.decode("utf-8", errors="ignore")
    cells = [[" "] * columns for _ in range(rows)]
    row = col = 0

    def draw(chunk):
        nonlocal col
        for char in chunk:
            if not 0 <= row < rows or col >= columns:
                break
            if unicodedata.combining(char):
                if col:
                    cells[row][col - 1] += char
                continue
            cells[row][col] = char
            width = 2 if unicodedata.east_asian_width(char) in {"W", "F"} else 1
            if width == 2 and col + 1 < columns:
                cells[row][col + 1] = ""
            col += width

    end = 0
    for control in CONTROL.finditer(text):
        draw(text[end:control.start()])
        end = control.end()
        args, _, command = control.groups()
        if command == "H":
            row, col = (int(value) - 1 for value in args.split(";"))
        elif command == "J" and args == "2":
            cells = [[" "] * columns for _ in range(rows)]
        elif command == "K" and args == "2" and 0 <= row < rows:
            cells[row] = [" "] * columns
    draw(text[end:])
    return "\n".join("".join(line).rstrip() for line in cells)


class Terminal:
    def __init__(self, master, slave):
        self.master = master
        self.slave = slave
        self.raw = b""
        self.resize(80, 24)

    def resize(self, columns, rows):
        self.columns, self.rows = columns, rows
        fcntl.ioctl(self.slave, termios.TIOCSWINSZ, struct.pack("HHHH", rows, columns, 0, 0))

    def send(self, text):
        os.write(self.master, text if isinstance(text, bytes) else text.encode())

    def read(self, timeout):
        ready, _, _ = select.select([self.master], [], [], timeout)
        if ready:
            self.raw += os.read(self.master, 65536)
        return bool(ready)

    def capture(self):
        end = self.raw.rfind(SYNC_END)
        frame = self.raw[:end] if end >= 0 else self.raw
        return screen(frame, self.columns, self.rows)

    def wait(self, want):
        limit = time.monotonic() + 6
        predicate = want if callable(want) else lambda: want in self.capture()
        while not predicate():
            if not self.read(max(0, limit - time.monotonic())):
                raise AssertionError(f"Expected screen or terminal update {want!r}\n{self.capture()}")
        return self.capture()


def run(tty, child, theme):
    tty.wait("fixture/fast")
    tty.send(b"\x1b[?0u")
    tty.wait(lambda: b"\x1b[>1u" in tty.raw)
    tty.send("/mo\t\r")
    tty.wait("Select model")
    tty.send("precise\r")
    tty.wait("fixture/precise")
    tty.send(b"\x1bm")
    tty.wait("Select model")
    tty.send(b"\x1b")
    tty.wait(lambda: "Select model" not in tty.capture())

    tty.send("/settings\r")
    tty.wait("Settings")
    tty.send("\r")
    tty.wait("Theme")
    tty.send("fixture\r")
    tty.wait("Theme · fixture")
    assert b"\x1b[38;5;83m" in tty.raw, "custom palette was not applied"
    data = json.loads(theme.read_text())
    data["vars"]["green"] = 84
    theme.write_text(json.dumps(data))
    tty.wait(lambda: b"\x1b[38;5;84m" in tty.raw)
    tty.send(b"\x1b")
    tty.wait(lambda: "Settings" not in tty.capture())

    tty.send("/resume\r")
    tty.wait("Resume session")
    tty.send("\r")
    tty.wait("Archive answer")
    tty.send("/tree\r")
    tty.wait("Session root")
    tty.send("\r")
    tty.wait(lambda: "Archive answer" not in tty.capture())
    tty.send("/new\r")
    tty.wait("Started a new session")
    tty.send("/name PTY fixture\r")
    tty.wait("Session renamed")
    tty.send("/session\r")
    tty.wait("Name: PTY fixture")
    tty.send(b"\x1b")
    tty.wait(lambda: "Name: PTY fixture" not in tty.capture())

    tty.send("@two")
    tty.wait("two words.txt")
    tty.send("\t")
    tty.wait('@"two words.txt"')
    tty.send(b"\x15")
    tty.wait(lambda: '@"two words.txt"' not in tty.capture())

    tty.send(b"pty prompt\x1b[13;2uline two\x1b[200~\r\n" + "界 pasted".encode() + b"\x1b[201~\r")
    tty.wait("Streaming fixture…")
    tty.wait("Fixture tool result: 42")
    first_delta = tty.raw.index("Streaming fixture…".encode())
    later_delta = tty.raw.index("Streaming fixture… done.".encode())
    assert SYNC_END in tty.raw[first_delta:later_delta], "streaming did not paint before completion"
    assert "line two\n界 pasted" in tty.capture(), tty.capture()
    assert "Expanded result line" not in tty.capture(), tty.capture()
    tty.send(b"\x0f")
    tty.wait("Expanded result line")
    clears = tty.raw.count(b"\x1b[2J")
    tty.resize(54, 21)
    child.send_signal(signal.SIGWINCH)
    tty.wait(lambda: tty.raw.count(b"\x1b[2J") > clears)
    tty.wait("Expanded result line")
    tty.send(b"\x1b")
    captured = tty.wait("context 30%")
    assert "Request aborted" in captured and "Tool: fixture · done" in captured, captured

    tty.send("/copy\r")
    tty.wait("Copied last assistant message")
    assert b"\x1b]52;c;U3RyZWFtaW5n" in tty.raw
    tty.send(b"abc\x1b[D\x04")
    tty.wait("› ab")
    tty.send(b"\x03")
    tty.wait(lambda: "› ab" not in tty.capture())
    tty.send(b"\x04")
    tty.wait(lambda: b"\x1b[?1049l" in tty.raw)
    assert child.wait(5) == 0
    return captured


def fixture_theme():
    colors = dict.fromkeys("""
        accent border borderAccent borderMuted success error warning muted dim text thinkingText
        selectedBg userMessageBg userMessageText customMessageBg customMessageText customMessageLabel
        toolPendingBg toolSuccessBg toolErrorBg toolTitle toolOutput mdHeading mdLink mdLinkUrl mdCode
        mdCodeBlock mdCodeBlockBorder mdQuote mdQuoteBorder mdHr mdListBullet toolDiffAdded
        toolDiffRemoved toolDiffContext syntaxComment syntaxKeyword syntaxFunction syntaxVariable
        syntaxString syntaxNumber syntaxType syntaxOperator syntaxPunctuation thinkingOff thinkingMinimal
        thinkingLow thinkingMedium thinkingHigh thinkingXhigh bashMode
    """.split(), "")
    colors.update({"accent": "accent", "border": "#1a4", "thinkingText": "oklch(65% 0.2 140)"})
    return {
        "name": "fixture",
        "vars": {"green": 83, "accent": "green"},
        "colors": colors,
    }


def main():
    with tempfile.TemporaryDirectory(prefix="leanpi-tui-") as tmp:
        path = Path(tmp)
        (path / "two words.txt").touch()
        agent = path / "agent"
        agent.mkdir()
        (agent / "themes").mkdir()
        theme = agent / "themes" / "fixture.json"
        theme.write_text(json.dumps(fixture_theme()))
        (agent / "keybindings.json").write_text(json.dumps({"app.model.select": ["alt+m"]}))
        env = {**os.environ, "PI_CODING_AGENT_DIR": str(agent), "HOME": tmp, "LEANPI_TEST_TUI": "1"}

        master, slave = pty.openpty()
        try:
            tty = Terminal(master, slave)
            initial = termios.tcgetattr(slave)
            with subprocess.Popen([BIN], cwd=path, env=env, stdin=slave, stdout=slave, stderr=slave) as child:
                try:
                    captured = run(tty, child, theme)
                    while tty.read(0):
                        pass
                finally:
                    if child.poll() is None:
                        child.kill()
            assert termios.tcgetattr(slave) == initial, "raw termios flags were not restored"
            assert json.loads((agent / "settings.json").read_text())["theme"] == "fixture"
            for mode in (b"1049", b"2004", b"2026"):
                assert tty.raw.rfind(b"\x1b[?" + mode + b"l") > tty.raw.rfind(b"\x1b[?" + mode + b"h") >= 0
            assert tty.raw.rfind(b"\x1b[?25h") > tty.raw.rfind(b"\x1b[?25l") >= 0
            assert tty.raw.count(b"\x1b[>1u") == tty.raw.count(b"\x1b[<u") == 1
            print("Interactive PTY passed (streaming, tool expansion, resize, Escape, and terminal restoration)")
            print("Captured screen after resize and Escape")
            for line in captured.splitlines():
                if line:
                    print("<fixture cwd>" if str(path.resolve()).startswith(line) else line)
        finally:
            os.close(master)
            os.close(slave)


if __name__ == "__main__":
    main()
