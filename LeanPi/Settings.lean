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

private def projectTrusted (dir cwd : FilePath) (global : Json) : IO Bool := do
  let trust ← readSettings (dir / "trust.json")
  let fields ← IO.ofExcept trust.getObj?
  unless fields.toList.all (fun (_, value) => value.isNull || value.getBool?.isOk) do
    throw (IO.userError s!"Invalid project trust decisions in {dir / "trust.json"}")
  let decisions ← (fields.toList.filterMap fun (key, value) =>
    if (FilePath.mk key).isAbsolute && !key.contains '\x00' then value.getBool?.toOption.map (key, ·)
    else none).mapM fun (key, value) => return (← Tools.absolutePath "/" key, value)
  let mut current := some (← (try IO.FS.realPath cwd catch _ => pure cwd))
  while let some path := current do
    if let some decision := decisions.lookup path then return decision
    current := path.parent.filter (· != path)
  -- Pi's default is to ask. LeanPi uses persisted decisions and global policy.
  return (global.getObjValAs? String "defaultProjectTrust").toOption == some "always"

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
  projectTrusted : Bool := false
  sessionDir : Option String := none
  shellPath : Option String := none
  shellCommandPrefix : Option String := none
  defaultProvider : Option String := none
  defaultModel : Option String := none
  defaultThinkingLevel : Option String := none
  compaction : Array Json := #[]
  steeringMode : Agent.QueueMode := .oneAtATime
  followUpMode : Agent.QueueMode := .oneAtATime
  tools : Array ToolDeclaration := #[]

def load (dir cwd : FilePath) : IO Config := do
  let global ← readSettings (dir / "settings.json")
  let startupProject ← (readSettings (cwd / ".pi" / "settings.json")).toBaseIO
  let trusted ← projectTrusted dir cwd global
  let project ← if trusted then IO.ofExcept startupProject else pure (Json.mkObj [])
  let setting (key : String) :=
    (project.getObjValAs? String key).toOption.or (global.getObjValAs? String key).toOption
  let shellSetting (key : String) : IO (Option String) := do
    let value := (project.getObjVal? key).toOption.or (global.getObjVal? key).toOption
    match value with
    | none | some .null => return none
    | some value =>
      let .ok value := value.getStr? | throw (IO.userError s!"Expected a string for {key}")
      return some value
  let queueMode (value : Option String) : Agent.QueueMode := if value == some "all" then .all else .oneAtATime
  let mut names := Tools.defaultNames
  for layer in [global, project] do
    if let .ok entries := layer.getObjValAs? (Array String) "defaultTools" then
      names := applyTools names entries
  return {
    projectTrusted := trusted
    sessionDir := (startupProject.toOption.bind fun value =>
      (value.getObjValAs? String "sessionDir").toOption).or (global.getObjValAs? String "sessionDir").toOption
    shellPath := ← shellSetting "shellPath"
    shellCommandPrefix := ← shellSetting "shellCommandPrefix"
    defaultProvider := setting "defaultProvider"
    defaultModel := setting "defaultModel"
    defaultThinkingLevel := setting "defaultThinkingLevel"
    compaction := #[global, project].filterMap fun value => (value.getObjVal? "compaction").toOption
    steeringMode := queueMode ((setting "steeringMode").or (setting "queueMode"))
    followUpMode := queueMode (setting "followUpMode")
    tools := names.filterMap Tools.declaration }

def sessionDirectory (config : Config) (cwd : FilePath) (explicit : Option String) : IO (Option FilePath) := do
  let env ← IO.getEnv "PI_CODING_AGENT_SESSION_DIR"
  let path := (explicit.filter (! ·.isEmpty)).or ((env.filter (! ·.isEmpty)).or (config.sessionDir.filter (! ·.isEmpty)))
  path.mapM (Tools.absolutePath cwd)

end LeanPi.Settings
