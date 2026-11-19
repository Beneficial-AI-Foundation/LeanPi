"""Disposable filesystem, process, and local-provider regressions for the R1 review."""

import json
import os
from pathlib import Path
import resource
import signal
import stat
import subprocess
import tempfile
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
