"""Exercise package commands with only local npm and Git sources."""

import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile


BIN = Path("SRC/LEAN/.lake/build/bin/leanpi").resolve()


def run_tests():
    with tempfile.TemporaryDirectory(prefix="leanpi-packages-") as temporary:
        root = Path(temporary).resolve()
        home, agent, project, fixture, remote = (root / name for name in
                                                  ("home", "agent", "project", "fixture", "origin.git"))
        for directory in (home, agent, project, fixture, remote):
            directory.mkdir()
        env = {
            "HOME": str(home),
            "PATH": os.environ["PATH"],
            "PI_CODING_AGENT_DIR": str(agent),
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_TERMINAL_PROMPT": "0",
            "GIT_AUTHOR_NAME": "Fixture",
            "GIT_AUTHOR_EMAIL": "fixture@example.invalid",
            "GIT_COMMITTER_NAME": "Fixture",
            "GIT_COMMITTER_EMAIL": "fixture@example.invalid",
            "GIT_ALLOW_PROTOCOL": "file",
            "npm_config_offline": "true",
            "npm_config_ignore_scripts": "true",
            "npm_config_cache": str(home / ".npm"),
        }

        def run(*args, cwd=project, failed=False):
            result = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=15)
            assert (result.returncode != 0) == failed, (args, result.returncode, result.stdout, result.stderr)
            return result.stderr if failed else result.stdout

        def pi(*args, **kwargs):
            return run(str(BIN), *args, **kwargs)

        def settings(path=agent):
            return json.loads((path / "settings.json").read_text())

        (agent / "settings.json").write_text('{"theme":"dark"}')
        assert pi("list") == "No packages installed.\n"
        for args in [("update", "--models"), ("update", "--all")]:
            assert "LeanPi does not support" in pi(*args, failed=True)
        # --update runs scripts/update.sh only from a binary inside a LeanPi checkout.
        lone = root / "lone" / "leanpi"
        lone.parent.mkdir()
        shutil.copy2(BIN, lone)
        assert "Cannot update" in run(str(lone), "--update", failed=True)

        for directory in ("skills/demo", "prompts", "themes", "extensions/nested"):
            (fixture / directory).mkdir(parents=True)
        theme = runpy.run_path(str(Path(__file__).with_name("tui.py")))["fixture_theme"]()
        files = {
            "skills/demo/SKILL.md": "---\nname: demo\ndescription: Package fixture.\n---\nHello\n",
            "prompts/demo.md": "Shared prompt.\n",
            "themes/demo.json": json.dumps(theme),
            "extensions/demo.ts": 'throw new Error("must never load");\n',
            "extensions/nested/index.js": 'throw new Error("must never load");\n',
        }
        for path, contents in files.items():
            (fixture / path).write_text(contents)
        (fixture / "extensions/nested/helper.js").write_text("// helper, not an entry point")
        (fixture / "package.json").write_text('{"name":"@fixture/demo","version":"1.0.0"}')
        tar = fixture / run("npm", "pack", "--silent", cwd=fixture).strip()
        npm = "npm:" + os.path.relpath(tar, project)
        # S15: reject before npm touches the install root or settings.
        config = agent / "settings.json"
        original = config.read_bytes()
        for malformed in [None, {"source": npm}]:
            invalid = json.dumps({"theme": "dark", "packages": malformed}).encode()
            config.write_bytes(invalid)
            assert "packages must be an array" in pi("install", npm, failed=True)
            assert config.read_bytes() == invalid and not (agent / "npm").exists()
        config.write_bytes(original)
        pi("install", npm)
        assert (agent / "npm/node_modules/@fixture/demo/package.json").exists()
        inventory = pi("list")
        assert all(name in inventory for name in files), inventory
        assert "extensions: extensions/demo.ts (not supported by LeanPi)" in inventory
        assert "helper.js" not in inventory
        assert settings()["theme"] == "dark"
        installed_npm = agent / "npm/node_modules/@fixture/demo"
        (agent / "settings.json").write_text(json.dumps({
            **settings(), "npmCommand": ["/usr/bin/env", "--", "npm"],
        }))
        archived_npm = root / "previous-npm"
        installed_npm.rename(archived_npm)
        # S19: a local flag must never broaden an update to user packages.
        for args in [("update", "--extensions", "-l"), ("list", "--local")]:
            assert "Unknown option" in pi(*args, failed=True)
            assert not installed_npm.exists()
        output = pi("update", "--extensions")
        assert "Updated 1 package" in output and installed_npm.is_dir(), output
        assert settings()["npmCommand"] == ["/usr/bin/env", "--", "npm"]

        run("git", "init", "-b", "main", cwd=remote)
        (remote / "prompts").mkdir()
        readme = remote / "prompts/git-demo.md"
        readme.write_text("First version.")
        run("git", "add", ".", cwd=remote)
        run("git", "commit", "-m", "fixture one", cwd=remote)
        run("git", "tag", "fixture-one", cwd=remote)
        git = remote.as_uri()
        pi("install", git, "-l")
        installed = project / ".pi/git/file" / str(remote).removeprefix("/").removesuffix(".git")
        assert (installed / "prompts/git-demo.md").read_text() == "First version."
        assert settings(project / ".pi") == {"packages": [git]}
        assert "Project packages:" not in pi("list")
        # S20: the last trust flag takes effect, including the short aliases.
        assert "Project packages:" not in pi("list", "--approve", "-na")
        assert "Project packages:" in pi("list", "--no-approve", "-a")
        (agent / "trust.json").write_text(json.dumps({str(project): True}))

        # HTTPS and shorthand use Pi's host/path layout, with Git redirecting to our local fixture.
        run("git", "config", "--global", f"url.{git}.insteadOf", "https://fixture.invalid/owner/demo")
        pi("install", "git:fixture.invalid/owner/demo@fixture-one")
        managed = agent / "git/fixture.invalid/owner/demo"
        assert (managed / "prompts/git-demo.md").read_text() == "First version."
        pi("remove", "https://fixture.invalid/owner/demo")
        assert not managed.exists()
        assert readme.exists()
        # S21: the configured ref is a single revision, never a refspec or expression.
        for ref in ["main:other", "main ", "ma in", "ma\tin", "ma\u2003in", "ma\x1fin",
                    "main..other", "main^", "~1", "-main", "+main"]:
            assert "Invalid git package source" in pi("install", f"{git}@{ref}", "-l", failed=True)
        # A host is never a path or an option, so no source's managed path leaves the managed directory as text.
        for source in ["git:git@../../x:a/b", "git:git@foo/bar:a/b", "ssh://-oProxyCommand=x@host/a/b"]:
            assert "Invalid git package source" in pi("install", source, "-l", failed=True)
        assert (installed / "prompts/git-demo.md").read_text() == "First version."

        readme.write_text("Second version.")
        run("git", "commit", "-am", "fixture two", cwd=remote)
        filtered = {"source": git, "skills": [], "prompts": ["prompts/git-demo.md"]}
        setting = project / ".pi/settings.json"
        setting.write_text(json.dumps({"theme": "custom", "packages": [filtered]}))
        old_config = setting.read_bytes()
        # S26: the documented singular flag updates the same configured source.
        assert "Updated 1 package" in pi("update", "--extension", git)
        assert setting.read_bytes() == old_config
        assert "Project packages:" in pi("list") and f"{git} (filtered)" in pi("list")
        assert (installed / "prompts/git-demo.md").read_text() == "Second version."
        run("git", "clone", str(remote), str(root / "outside"))
        (root / "outside" / "canary").write_text("keep")
        (installed / "outside").symlink_to(root / "outside", target_is_directory=True)
        pi("uninstall", git, "--local")
        assert not installed.exists() and (root / "outside" / "canary").read_text() == "keep"
        assert settings(project / ".pi") == {"theme": "custom", "packages": []}

        installed.symlink_to(root / "outside", target_is_directory=True)
        setting.write_bytes(old_config)
        assert "Expected a managed directory" in pi("remove", git, "-l", failed=True)
        assert (root / "outside" / "canary").exists() and setting.read_bytes() == old_config
        installed.unlink()
        warning = pi("-p", "--no-session", "no package startup install", failed=True)
        assert "leanpi install <source> or leanpi update-packages" in warning, warning
        assert not installed.exists()
        assert "Updated 1 package" in pi("update-packages")
        assert installed.is_dir()
        pi("uninstall", git, "-l")

        path = os.path.relpath(fixture, project)
        pi("install", path)
        assert settings()["packages"][-1] == os.path.relpath(fixture, agent)
        pi("remove", str(fixture))
        assert (fixture / "prompts/demo.md").exists()
        pi("remove", npm)
        assert not (agent / "npm/node_modules/@fixture/demo").exists()
        assert settings() == {"theme": "dark", "packages": [], "npmCommand": ["/usr/bin/env", "--", "npm"]}
        # Revalidate inside the write lock if settings changed during npm's work.
        concurrent = '{"theme":"light","packages":false}'
        config.write_text(json.dumps({**settings(), "npmCommand": [
            sys.executable, "-c", "import pathlib, sys; pathlib.Path(sys.argv[1]).write_text(sys.argv[2])",
            str(config), concurrent,
        ]}))
        assert "packages must be an array" in pi("install", npm, failed=True)
        assert config.read_text() == concurrent
        assert not (home / ".pi").exists()
        print("Pi package commands passed with local Git and npm fixtures")


if __name__ == "__main__":
    run_tests()
