import CODE.LeanPi.Frontmatter
import CODE.LeanPi.Resources

namespace LeanPi.Skills
open Lean System

structure Skill where
  name : String
  description : String
  path : FilePath
  explicitOnly : Bool := false
  deriving Inhabited

def load (paths : Array FilePath) : IO (Array Skill × Array String) := do
  let mut skills := #[]
  let mut warnings := #[]
  for path in paths do
    let declared := path.fileName == some "SKILL.md"
    let fields ← try
      pure (some (← Frontmatter.parse (← IO.FS.readFile path)).fields)
    catch error =>
      if declared then warnings := warnings.push s!"{path}: {error}"
      pure none
    if let some fields := fields then
      let description := (fields.getObjValAs? String "description").toOption.getD ""
      let name := ((fields.getObjValAs? String "name").toOption.filter (!·.isEmpty)).getD
        ((path.parent.bind FilePath.fileName).getD "")
      if description.trimAscii.isEmpty then
        if declared then warnings := warnings.push s!"{path}: description is required"
      else
        if name.length > 64 || name.isEmpty || name.startsWith "-" || name.endsWith "-" ||
            (name.splitOn "--").length > 1 ||
            !name.toList.all (fun c => ('a' <= c && c <= 'z') || c.isDigit || c == '-') then
          warnings := warnings.push s!"{path}: invalid skill name \"{name}\""
        if description.length > 1024 then
          warnings := warnings.push s!"{path}: description exceeds 1024 characters"
        if let some winner := skills.find? (fun skill : Skill => skill.name == name) then
          warnings := warnings.push s!"{path}: skill name \"{name}\" collides with {winner.path}"
        else
          skills := skills.push {
            name, description, path
            explicitOnly := (fields.getObjValAs? Bool "disable-model-invocation").toOption == some true }
  return (skills, warnings)

private def xml (value : String) : String :=
  let value := ((value.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"
  (value.replace "\"" "&quot;").replace "'" "&apos;"

def format (skills : Array Skill) (reader : String) : String := Id.run do
  let visible := skills.filter (!·.explicitOnly)
  if visible.isEmpty then return ""
  let hint := if reader == "read" then "the read tool" else "bash"
  let items := visible.toList.map fun skill =>
    s!"  <skill>\n    <name>{xml skill.name}</name>\n    <description>{xml skill.description}</description>\n    <location>{xml skill.path.toString}</location>\n  </skill>"
  return String.intercalate "\n" ([
    "The following skills provide specialized instructions for specific tasks.",
    s!"Use {hint} to load a skill's file when the task matches its description.",
    "Resolve relative paths against the skill's directory (parent of SKILL.md). Use absolute paths in tool calls.",
    "", "<available_skills>"] ++ items ++ ["</available_skills>"])

def expand (skills : Array Skill) (text : String) : IO String := do
  unless text.startsWith "/skill:" do return text
  let name := ((text.drop 7).takeWhile (· != ' ')).toString
  let some skill := skills.find? (·.name == name) | return text
  try
    let body := (← Frontmatter.parse (← IO.FS.readFile skill.path)).body.trimAscii.toString
    let args := (text.drop (7 + name.length)).trimAscii.toString
    let dir := skill.path.parent.getD "."
    let block := s!"<skill name=\"{xml name}\" location=\"{xml skill.path.toString}\">\nReferences are relative to {dir}.\n\n{body}\n</skill>"
    return if args.isEmpty then block else block ++ "\n\n" ++ args
  catch error =>
    IO.eprintln s!"{skill.path}: {error}"
    return text

end LeanPi.Skills
