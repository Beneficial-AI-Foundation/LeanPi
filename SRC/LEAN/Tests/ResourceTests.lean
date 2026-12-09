import CODE.LeanPi.Prompt
import CODE.LeanPi.Templates
import CODE.LeanPi.Tui.Theme

open Lean LeanPi System

private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"Resource test failed: {label}")

private def write (path : FilePath) (contents : String) : IO Unit := do
  if let some parent := path.parent then IO.FS.createDirAll parent
  IO.FS.writeFile path contents

private def skill (name body : String) : String :=
  s!"---\nname: {name}\ndescription: 'Use < and & safely'\n---\n{body}\n"

private def checkDiscovery (root : FilePath) : IO Unit := do
  let dir := root / "agent"
  let cwd := root / "project" / "sub"
  let project := cwd / ".pi"
  IO.FS.createDirAll (root / "project" / ".git")
  write (root / ".agents" / "skills" / "outside" / "SKILL.md") (skill "p6-outside" "Outside repo")
  write (root / "project" / ".agents" / "skills" / "ancestor" / "SKILL.md") (skill "p6-ancestor" "Ancestor")
  write (dir / "skills" / "shared" / "SKILL.md") (skill "p6-shared" "Global")
  write (dir / "skills" / "p6-standalone.md") (skill "p6-standalone" "Standalone")
  write (dir / "skills" / "group" / "hidden" / "SKILL.md") (skill "p6-hidden" "Ignored")
  write (dir / "skills" / "group" / ".ignore") "hidden/\n"
  write (dir / "skills" / "group" / "stray.md") (skill "p6-stray" "Stray")
  write (dir / "skills" / "skip" / "SKILL.md") (skill "p6-skip" "Disabled")
  write (dir / "skills" / "yes" / "SKILL.md") (skill "p6-yes" "Enabled")
  write (dir / "skills" / "broken" / "SKILL.md") "---\nname: [broken\n---\n"
  write (dir / "skills" / "no-description" / "SKILL.md") "---\nname: no-description\n---\n"
  write (dir / "external" / "manual.md") "---\nname: p6-manual\ndescription: Manual only\ndisable-model-invocation: true\n---\nRead this now.\n"
  write (project / "skills" / "shared" / "SKILL.md") (skill "p6-shared" "Project wins")
  write (dir / "prompts" / "p6-review.md") "Global prompt"
  write (project / "prompts" / "p6-review.md") "---\nargument-hint: '<focus>'\n---\nReview $1 and ${@:2}.\n"
  write (project / "prompts" / "nested" / "p6-nested.md") "Nested $1"
  write (dir / "package" / "package.json") r#"{"pi":{"prompts":["custom/**/*.md"],"skills":["extras"]}}"#
  write (dir / "package" / "custom" / "nested" / "p6-package.md") "From package"
  write (dir / "package" / "custom" / "p6-filtered.md") "Filtered"
  write (dir / "package" / "extras" / "thing" / "SKILL.md") (skill "p6-package-skill" "From package")
  write (dir / "npm" / "node_modules" / "@scope" / "fixture" / "skills" / "cached" / "SKILL.md")
    (skill "p6-managed-npm" "From npm")
  write (dir / "npm" / "node_modules" / "delta" / "prompts" / "p6-delta-keep.md") "Base package"
  write (dir / "npm" / "node_modules" / "delta" / "prompts" / "p6-delta-skip.md") "Excluded by project"
  write (dir / "git" / "github.com" / "owner" / "repo" / "prompts" / "p6-managed-git.md") "From git"
  write (dir / "settings.json") r#"{"skills":["external","!skills/*/SKILL.md","+skills/shared","+skills/yes","-skills/skip","+skills/broken","+skills/no-description"],"packages":[{"source":"./package","prompts":["!**/p6-filtered.md"]},"npm:@scope/fixture","git:github.com/owner/repo","npm:delta"],"extensions":["./hello.ts"],"enableSkillCommands":false}"#
  write (project / "settings.json") r#"{"prompts":["prompts/nested/p6-nested.md"],"enableSkillCommands":true,"defaultTools":["bash"],"packages":[{"source":"npm:delta","autoload":false,"prompts":["-prompts/p6-delta-skip.md"]}]}"#
  write (project / "SYSTEM.md") "Project system instructions"
  let untrustedSettings ← Settings.load dir cwd
  let untrusted ← Templates.discover dir cwd untrustedSettings
  check "project resources require trust" (untrusted.paths.askToTrust && !untrustedSettings.projectTrusted &&
    untrustedSettings.tools.size > 1 && !(untrusted.skills.any (·.name == "p6-ancestor")) &&
    (untrusted.templates.find? (·.name == "p6-review")).any (·.body == "Global prompt"))
  check "an untrusted project's settings and roots are not used"
    (untrustedSettings.project.isNone && untrusted.paths.project.isNone &&
      untrusted.paths.setting "enableSkillCommands" == some false &&
      !(untrusted.templates.any (·.name == "p6-nested")))
  let parentKey := (root / "project").toString ++ "/./"
  let trustPath := dir / "trust.json"
  write trustPath ((Json.mkObj [(parentKey, toJson true)]).compress)
  let trustedSettings ← Settings.load dir cwd
  let loaded ← Templates.discover dir cwd trustedSettings
  let parts ← Prompt.sections dir cwd trustedSettings.tools trustedSettings.project loaded.skills
  check "single normalized trust decision gates system prompt, tools, and resources"
    (trustedSettings.projectTrusted && !loaded.paths.askToTrust &&
      trustedSettings.tools.map (·.name) == #["bash"] && (Prompt.render parts).startsWith "Project system instructions")
  let skillNames := loaded.skills.map (·.name)
  let templateNames := loaded.templates.map (·.name)
  check "Pi skill locations and override rules"
    (#["p6-ancestor", "p6-shared", "p6-standalone", "p6-yes", "p6-manual",
      "p6-package-skill", "p6-managed-npm"].all skillNames.contains &&
      #["p6-outside", "p6-hidden", "p6-stray", "p6-skip", "p6-broken"].all (!skillNames.contains ·))
  check "project settings override global skill commands" (loaded.paths.setting "enableSkillCommands" == some true)
  check "project skill takes precedence" ((loaded.skills.find? (·.name == "p6-shared")).any (·.path == project / "skills" / "shared" / "SKILL.md"))
  check "conventional and explicit directories, package glob and package filter"
    (#["p6-review", "p6-nested", "p6-package", "p6-managed-git"].all templateNames.contains &&
      !templateNames.contains "p6-filtered")
  check "project package delta filters user's installed package"
    (templateNames.contains "p6-delta-keep" && !templateNames.contains "p6-delta-skip")
  check "diagnostics" (loaded.warnings.any (·.startsWith "Skipped executable") &&
    loaded.warnings.any (fun warning => (warning.splitOn "description is required").length > 1))
  let format := Skills.format loaded.skills "read"
  check "skill prompt escapes XML and hides explicit-only skills" ((format.splitOn "&lt; and &amp;").length > 1 &&
    (format.splitOn "p6-manual").length == 1)
  let invoked ← loaded.expand "/skill:p6-manual a user request"
  check "explicit invocation loads body and preserves request" (invoked.startsWith "<skill name=\"p6-manual\"" &&
    invoked.endsWith "Read this now.\n</skill>\n\na user request")
  check "template command precedence, quoting and slice"
    ((← loaded.expand "/p6-review \"API shape\" one two") == "Review API shape and one two.")
  let alias := cwd.toString ++ "/."
  write trustPath ((Json.mkObj [(parentKey, toJson true), (alias, toJson true), ("/unrelated", .null)]).compress)
  Settings.setProjectTrust dir cwd false
  let trust ← Resources.readJson trustPath
  let denied ← Settings.load dir cwd
  let resources ← Templates.discover dir cwd denied
  let parts ← Prompt.sections dir cwd denied.tools denied.project resources.skills
  check "saving trust removes normalized aliases and preserves other decisions"
    ((trust.getObjValAs? Bool cwd.toString).toOption == some false && !(trust.getObjVal? alias).isOk &&
      (trust.getObjValAs? Bool parentKey).toOption == some true && (trust.getObjVal? "/unrelated").toOption == some .null &&
      (← IO.FS.readFile trustPath).endsWith "}\n")
  check "a nearer saved denial gates the whole project"
    (!denied.projectTrusted && !resources.paths.askToTrust && denied.tools.size > 1 &&
      !(Prompt.render parts).contains "Project system instructions" &&
      !(resources.skills.any (·.name == "p6-ancestor")))
  let allow := Json.renderString cwd.toString ++ ":true"
  let deny := Json.renderString alias ++ ":false"
  for entries in [allow ++ "," ++ deny, deny ++ "," ++ allow] do
    write trustPath ("{" ++ entries ++ "}")
    let decision ← Settings.load dir cwd
    check "S6 conflicting normalized trust keys deny in either order"
      (!decision.projectTrusted && !decision.askToTrust)

private def checkThemes (root : FilePath) : IO Unit := do
  let dir := root / "themes"
  let source := dir / "brand.json"
  let colors := Tui.requiredThemeColors.toList.map fun key =>
    (key, if key == "accent" then toJson "alias" else toJson "")
  let theme := Json.mkObj [("name", toJson "branded"), ("colors", Json.mkObj colors),
    ("vars", Json.mkObj [("alias", toJson "primary"), ("primary", toJson (83 : Nat))])]
  write source theme.compress
  write (dir / "duplicate.json") theme.compress
  write (dir / "bad.json") r##"{"name":"bad","colors":{"accent":"#abc"}}"##
  write (dir / "unknown.json") r#"{"name":"unknown","colors":{"extra":""}}"#
  write (dir / "cycle.json") ((Json.mkObj [("name", toJson "cycle"), ("colors", Json.mkObj colors),
    ("vars", Json.mkObj [("alias", toJson "primary"), ("primary", toJson "alias")])]).compress)
  let (themes, warnings) ← Tui.loadThemes #[
    source, dir / "duplicate.json", dir / "bad.json", dir / "unknown.json", dir / "cycle.json"]
  check "theme validation, collision and variable errors" (themes.size == 1 && warnings.size == 4 &&
    warnings.any (fun w => (w.splitOn "Missing required color tokens").length > 1) &&
    warnings.any (fun w => (w.splitOn "Circular theme variable reference").length > 1))
  let palette ← Tui.loadTheme themes "branded"
  check "theme identity and lookup" (Tui.themeNames themes == #["system", "branded", "dark", "light"] &&
    Tui.fg palette "accent" == "\x1b[38;5;83m")
  check "inherits optional theme colors" (Tui.fg palette "scrollbarTrack" == Tui.fg palette "muted")
  write (root / "settings.json") r#"{"unknown":{"nested":3}}"#
  Tui.saveTheme root "branded/dark"
  let settings ← Resources.readJson (root / "settings.json")
  check "theme selection persists and preserves other settings"
    ((settings.getObjValAs? String "theme").toOption == some "branded/dark" && (settings.getObjVal? "unknown").isOk)

def main (args : List String) : IO Unit := do
  if let ["save-theme", dir, name] := args then
    IO.println "ready"
    (← IO.getStdout).flush
    return ← Tui.saveTheme ⟨dir⟩ name
  if args == ["list"] then
    let dir ← Settings.agentDir
    let cwd ← IO.currentDir
    let resources ← Templates.discover dir cwd (← Settings.load dir cwd)
    for warning in resources.paths.warnings do IO.eprintln warning
    IO.println (Json.mkObj [("skills", toJson ((resources.skills.map (·.name)).qsort (· < ·))),
      ("prompts", toJson ((resources.templates.map (·.name)).qsort (· < ·)))]).compress
  else
    let doc ← Frontmatter.parse "\uFEFF---\r\nname: test\r\ndescription: >-\r\n  A folded\r\n  description\r\nmetadata: {nested: [one, two]}\r\n---\r\n\r\nBody \r\n"
    check "YAML frontmatter, BOM, CRLF and folded scalar"
      ((doc.fields.getObjValAs? String "description").toOption == some "A folded description" && doc.body == "Body")
    check "argument tokens" (Templates.arguments "\"a \\\"b\\\"\" doesn't '' 'unclosed tail" ==
      #["a \"b\"", "doesn't", "", "'unclosed", "tail"])
    check "substitutions are single-pass and support defaults and slices"
      (Templates.substitute "$1|${2:-empty}|${ARGUMENTS:-none}|${@:0:1}|${@:3}|$10|${bogus}" #["$@", "", "third", "fourth"] ==
      "$@|empty|$@  third fourth|$@|third fourth||${bogus}")
    IO.FS.withTempDir fun dir => do
      checkDiscovery (← IO.FS.realPath dir)
    IO.FS.withTempDir checkThemes
    IO.println "Skill, prompt template, and theme tests passed"
