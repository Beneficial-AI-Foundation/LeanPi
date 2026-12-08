"""Compare LeanPi and the installed Pi's data-only discovery on a disposable copy."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


PI = """
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { join } from "node:path";
const dist = process.argv[2];
const load = (module) => import(pathToFileURL(join(dist, module)));
const { DefaultPackageManager } = await load("core/package-manager.js");
const { SettingsManager } = await load("core/settings-manager.js");
const { loadSkills } = await load("core/skills.js");
const { loadPromptTemplates } = await load("core/prompt-templates.js");
const cwd = process.cwd();
const agentDir = process.env.PI_CODING_AGENT_DIR;
const settings = JSON.parse(readFileSync(join(agentDir, "settings.json"), "utf8").replace(/^\uFEFF/, ""));
const settingsManager = SettingsManager.inMemory(settings, { projectTrusted: false });
const paths = await new DefaultPackageManager({ cwd, agentDir, settingsManager }).resolve();
const enabled = (resources) => resources.filter(item => item.enabled).map(item => item.path);
const skills = loadSkills({ cwd, agentDir, includeDefaults: false, skillPaths: enabled(paths.skills) }).skills;
const { templates } = loadPromptTemplates({
    cwd, agentDir, includeDefaults: false, promptPaths: enabled(paths.prompts),
});
const names = (items) => [...new Set(items.map(item => item.name))].sort();
console.log(JSON.stringify({ skills: names(skills), prompts: names(templates) }));
"""


def main():
    source = Path.home() / ".pi" / "agent"
    dist = Path.home() / ".local/lib/node_modules/@earendil-works/pi-coding-agent/dist"
    binary = Path("SRC/LEAN/.lake/build/bin/leanpi-resource-tests").resolve()
    with tempfile.TemporaryDirectory(prefix="leanpi-resource-comparison-") as tmp:
        directory = Path(tmp).resolve()
        agent = directory / "agent"
        agent.mkdir()
        shutil.copyfile(source / "settings.json", agent / "settings.json")
        for name in ("skills", "prompts"):
            shutil.copytree(source / name, agent / name, symlinks=True)
        cwd = directory / "comparison"
        cwd.mkdir()
        script = directory / "pi-resource-names.mjs"
        script.write_text(PI)
        env = {**os.environ, "PI_CODING_AGENT_DIR": str(agent), "PI_OFFLINE": "1",
               "npm_config_cache": str(directory / "npm-cache")}
        expected = json.loads(subprocess.check_output(["node", script, dist], cwd=cwd, env=env, timeout=45))
        observed = json.loads(subprocess.check_output([binary, "list"], cwd=cwd, env=env, timeout=45))
        assert observed == expected, {"Pi": expected, "LeanPi": observed}
        for kind, names in observed.items():
            print(f"{kind} ({len(names)}): " + ", ".join(names))


if __name__ == "__main__":
    main()
