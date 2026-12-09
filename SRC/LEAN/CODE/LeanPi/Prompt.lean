import CODE.LeanPi.Skills

namespace LeanPi.Prompt
open Lean System

private def contextFile (dir : FilePath) : IO (Option (FilePath × String)) := do
  for name in ["AGENTS.override.md", "AGENTS.md", "AGENTS.MD", "CLAUDE.md", "CLAUDE.MD"] do
    let path := dir / name
    if ((← (try some <$> path.metadata catch _ => pure none)).map (·.type)) == some .file then
      if let some text ← Settings.readOptional path then
        return some (path, text)
  return none

private def context (dir cwd : FilePath) : IO (List (FilePath × String)) := do
  let agentDir ← try IO.FS.realPath dir catch _ => pure dir
  let global ← contextFile agentDir
  let mut ancestors := []
  let mut current := some cwd
  while let some path := current do
    if path != agentDir then
      if let some found ← contextFile path then ancestors := found :: ancestors
    let parent := path.parent
    current := parent.filter (· != path)
  return global.toList ++ ancestors

private def systemFile (dir : FilePath) (project : Option Settings.ProjectAccess) (name : String) :
    IO (Option String) := do
  if let some project := project then
    if let some text ← Settings.readOptional (project.root / ".pi" / name) then
      return some text.trimAscii.toString
  return (← Settings.readOptional (dir / name)).map (·.trimAscii.toString)

private def wrapSection (name content : String) : String × String :=
  (name, s!"<{name}>\n{content}\n</{name}>")

def sections (dir cwd : FilePath) (tools : Array ToolDeclaration)
    (project : Option Settings.ProjectAccess) (skills : Array Skills.Skill := #[]) :
    IO (List (String × String)) := do
  let mut parts := []
  let custom := (← systemFile dir project "SYSTEM.md").getD ""
  if custom.isEmpty then
    let names := tools.toList.map (·.name)
    let toolLines := if names.isEmpty then "(none)" else
      String.intercalate "\n" (names.map fun name => s!"- {name}: {Tools.snippet name}")
    let rules := (if names.contains "bash" then ["Use bash for file operations like ls, rg, find"] else []) ++
      names.flatMap Tools.guidelines ++ ["Be concise in your responses", "Show file paths clearly when working with files"]
    parts := [("preamble", "You are a coding assistant running inside pi, a coding agent harness. Help users inspect files, run commands, and modify code."),
      wrapSection "tools" (toolLines ++ "\n\nAdditional tools may be available."),
      wrapSection "rules" (String.intercalate "\n" (rules.map ("- " ++ ·)))]
  else parts := [("preamble", custom)]
  if let some addendum ← systemFile dir project "APPEND_SYSTEM.md" then
    unless addendum.isEmpty do parts := parts ++ [wrapSection "addendum" addendum]
  let files ← context dir cwd
  unless files.isEmpty do
    let blocks := files.map fun (path, text) => s!"<project_instructions path=\"{path}\">\n{text}\n</project_instructions>"
    parts := parts ++ [wrapSection "project_context"
      (String.intercalate "\n\n" ("Project-specific instructions and guidelines:" :: blocks))]
  if let some reader := ["read", "bash"].find? (fun name => tools.any (·.name == name)) then
    let listing := Skills.format skills reader
    unless listing.isEmpty do parts := parts ++ [wrapSection "skills" listing]
  return parts ++ [wrapSection "cwd" (cwd.toString.replace "\\" "/")]

def render (parts : List (String × String)) : String :=
  String.intercalate "\n\n" (parts.map Prod.snd)

def update (history : Array Message) (parts : List (String × String)) (tools : Array ToolDeclaration) :
    IO (Option SystemMessage) := do
  let mut oldSections : List (String × Json) := []
  let mut oldTools : List (String × Json) := []
  let mut oldContent := ""
  let name (tool : Json) := (tool.getObjValAs? String "name").toOption.getD ""
  for message in history do
    if let .system saved := message then
      if !saved.content.textValue.isEmpty then oldContent := saved.content.textValue
      if let .ok patch := (saved.sections.getD .null).getObj? then
        for (key, value) in patch.toList do
          oldSections := oldSections.filter (·.1 != key)
          unless value.isNull do oldSections := (key, value) :: oldSections
      for tool in (saved.toolsRemoved.getD #[]) do
        oldTools := oldTools.filter (·.1 != name tool)
      for tool in (saved.toolsAdded.getD #[]) do
        oldTools := (name tool, tool) :: oldTools.filter (·.1 != name tool)
  let changes := (parts.filter (fun (key, value) => oldSections.lookup key != some (toJson value))).map
    (fun (key, value) => (key, toJson value))
  let removed := (oldSections.filter fun (key, _) => !(parts.any (·.1 == key))).map fun (key, _) => (key, Json.null)
  let declared := fun (tool : ToolDeclaration) => (toJson tool).setObjVal! "constrainedSampling"
    (Json.mkObj [("type", toJson "json_schema"), ("strict", toJson "prefer")])
  let addedTools := (tools.filter fun tool => oldTools.lookup tool.name != some (declared tool)).map declared
  let removedTools := oldTools.filterMap fun (name, _) =>
    if tools.any (·.name == name) then none else some (Json.mkObj [("name", toJson name)])
  if changes.isEmpty && removed.isEmpty && addedTools.isEmpty && removedTools.isEmpty && oldContent.isEmpty then
    return none
  return some {
    content := .text ""
    sections := if changes.isEmpty && removed.isEmpty then none else some (Json.mkObj (changes ++ removed))
    toolsAdded := if addedTools.isEmpty then none else some addedTools
    toolsRemoved := if removedTools.isEmpty then none else some removedTools.toArray
    timestamp := ← nowMs }

end LeanPi.Prompt
