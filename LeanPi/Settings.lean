import LeanPi.Agent

namespace LeanPi.Settings
open Lean System

def agentDir : IO FilePath := do
  let dir := (← IO.getEnv "PI_CODING_AGENT_DIR").getD ""
  if !dir.isEmpty && dir != "~" && !dir.startsWith "~/" then return ⟨dir⟩
  let some home ← IO.getEnv "HOME" | throw (IO.userError "Could not locate the Pi agent directory")
  let home : FilePath := ⟨home⟩
  if dir.isEmpty then return home / ".pi" / "agent"
  if dir == "~" then return home
  return home / (dir.drop 2).toString

def readOptional (path : FilePath) : IO (Option String) := do
  let contents ← try IO.FS.readFile path catch
    | .noFileOrDirectory .. => return none
    | error => throw error
  let bom := String.singleton (Char.ofNat 0xfeff)
  return some (if contents.startsWith bom then (contents.drop 1).toString else contents)

private def readSettings (path : FilePath) : IO Json := do
  let some contents ← readOptional path | return Json.mkObj []
  let .ok value := Json.parse contents | throw (IO.userError s!"Invalid settings JSON in {path}")
  unless value.getObj?.isOk do throw (IO.userError s!"Expected settings object in {path}")
  return value

private def modifier (name : String) : Bool := name.startsWith "+" || name.startsWith "-"

private def applyTools (base entries : Array String) : Array String := Id.run do
  let plain := entries.filter (!modifier ·)
  let mut selected := if entries.isEmpty || !plain.isEmpty then plain else base
  for entry in entries.filter modifier do
    let name := (entry.drop 1).toString
    if entry.startsWith "-" then
      selected := selected.filter (· != name)
    else if !selected.contains name then
      selected := selected.push name
  return selected

structure Config where
  defaultProvider : Option String := none
  defaultModel : Option String := none
  defaultThinkingLevel : Option String := none
  compaction : Array Json := #[]
  steeringMode : Agent.QueueMode := .oneAtATime
  followUpMode : Agent.QueueMode := .oneAtATime
  tools : Array ToolDeclaration := #[]

def load (dir cwd : FilePath) : IO Config := do
  let global ← readSettings (dir / "settings.json")
  let project ← readSettings (cwd / ".pi" / "settings.json")
  let setting (key : String) :=
    (project.getObjValAs? String key).toOption.or (global.getObjValAs? String key).toOption
  let queueMode (value : Option String) : Agent.QueueMode := if value == some "all" then .all else .oneAtATime
  let mut names := Tools.defaultNames
  for layer in [global, project] do
    if let .ok entries := layer.getObjValAs? (Array String) "defaultTools" then
      names := applyTools names entries
  return {
    defaultProvider := setting "defaultProvider"
    defaultModel := setting "defaultModel"
    defaultThinkingLevel := setting "defaultThinkingLevel"
    compaction := #[global, project].filterMap fun value => (value.getObjVal? "compaction").toOption
    steeringMode := queueMode ((setting "steeringMode").or (setting "queueMode"))
    followUpMode := queueMode (setting "followUpMode")
    tools := names.filterMap Tools.declaration }

end LeanPi.Settings
