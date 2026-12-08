import CODE.LeanPi.Agent
import CODE.LeanPi.Compat.Json
import CODE.LeanPi.Lock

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
  let .ok value := Compat.Json.parse contents | throw (IO.userError s!"Invalid settings JSON in {path}")
  unless value.getObj?.isOk do throw (IO.userError s!"Expected settings object in {path}")
  return value

private def lockPath (path : FilePath) : FilePath :=
  ⟨path.toString ++ ".lock"⟩

private def lockTime (path : FilePath) : IO (Option IO.FS.SystemTime) := do
  try
    let info ← path.symlinkMetadata
    return if info.type == .dir then some info.modified else none
  catch
    | .noFileOrDirectory .. => return none
    | error => throw error

/-- Apply one event to a settings or trust lock client (`LeanPi.Lock`). -/
private def lockEvent (client : IO.Ref Lock.LockClient) (event : Lock.LockEvent) : BaseIO Lock.LockEffect :=
  client.modifyGet fun s => (Lock.lockStep .real .config s event).swap

private def withConfigLock (path : FilePath) (action : IO Unit → IO α) : IO α := do
  -- Pi's settings and trust locks are mkdir locks beside the configured pathname.
  let lock := lockPath path
  let client ← IO.mkRef Lock.LockClient.init
  let mut seen : Option IO.FS.SystemTime := none
  let mut effect ← lockEvent client .begin
  repeat
    match effect with
    | .mkdir =>
      let created ← try
          IO.FS.createDir lock
          pure true
        catch
          | .alreadyExists .. => pure false
          | error => throw error
      effect ← lockEvent client (.mkdirResult created)
    | .stat =>
      seen ← lockTime lock
      effect ← match seen with
        | some time => do
          let modified := time.sec * 1000 + Int.ofNat (time.nsec.toNat / 1000000)
          lockEvent client (.statResult true (Int.ofNat (← nowMs) - modified).toNat)
        | none => lockEvent client (.statResult false 0)
    | .stat2 => effect ← lockEvent client (.stat2Result ((← lockTime lock) == seen))
    | .removeStale =>
      try IO.FS.removeDir lock catch
        | .noFileOrDirectory .. => pure ()
        | error => throw error
      effect ← lockEvent client .removed
    | .wait =>
      IO.sleep 20
      effect ← lockEvent client (.waited false)
    | .gaveUp => throw (IO.userError s!"Could not lock {path}")
    | .record => break
    | _ => throw (IO.userError s!"Could not lock {path}")
  let time ← lockTime lock
  let commit := do
    unless (← lockEvent client .commitRequested) == .commit do throw (IO.userError s!"Lost lock for {path}")
  try
    unless (← lockEvent client .recorded) == .runAction do throw (IO.userError s!"Lost lock for {path}")
    action commit
  finally
    if (← lockEvent client .finish) == .releaseStat then
      if (← lockEvent client (.releaseResult (time.isSome && (← lockTime lock) == time))) == .releaseRemove then
        IO.FS.removeDir lock
        discard (lockEvent client .releaseRemoved)

private def readConfig (path : FilePath) : IO Json := do
  if !(← path.pathExists) && !(← (lockPath path).pathExists) then return Json.mkObj []
  withConfigLock path fun _ => readSettings path

private partial def configFormat (value : Json) : Std.Format :=
  match value with
  | .arr items => block "[" (items.toList.map configFormat) "]"
  | .obj fields => block "{" (fields.toList.map fun (k, v) =>
      Std.Format.text (Json.renderString k ++ ": ") ++ configFormat v) "}"
  | other => .text other.compress
where
  block (left : String) (body : List Std.Format) (right : String) : Std.Format :=
    let fields := Std.Format.joinSep body ("," ++ Std.Format.line)
    if body.isEmpty then .text (left ++ right)
    else .text left ++ .nest 2 (.line ++ fields) ++ .line ++ .text right

private def canonical (path : FilePath) : IO FilePath := do
  let path ← Tools.absolutePath (← IO.currentDir) path.toString
  try IO.FS.realPath path catch _ => pure path

private def trustKey (key : String) : IO (Option FilePath) := do
  if !(FilePath.mk key).isAbsolute || key.contains '\x00' then return none
  return some (← Tools.absolutePath "/" key)

private def trustEntries (path : FilePath) (value : Json) : IO (List (String × Json)) := do
  let entries := (← IO.ofExcept value.getObj?).toList
  unless entries.all (fun (_, decision) => decision.isNull || decision.getBool?.isOk) do
    throw (IO.userError s!"Invalid project trust decisions in {path}")
  return entries

/-- Read-modify-write of the global settings.json under Pi's lock; `update` gets an object. -/
def updateSettings (dir : FilePath) (update : Json → Except String Json) : IO Unit := do
  IO.FS.createDirAll dir
  let path := dir / "settings.json"
  withConfigLock path fun commit => do
    let updated ← IO.ofExcept (update (← readSettings path))
    commit
    FileIO.writeInPlace path.toString (configFormat updated |>.pretty |>.toUTF8) none

def setTheme (dir : FilePath) (name : String) : IO Unit :=
  updateSettings dir fun json => .ok (json.setObjVal! "theme" (toJson name))

def setProjectTrust (dir cwd : FilePath) (trusted : Bool) : IO Unit := do
  IO.FS.createDirAll dir
  let path := dir / "trust.json"
  let cwd ← canonical cwd
  withConfigLock path fun commit => do
    let entries ← trustEntries path (← readSettings path)
    let entries ← entries.filterM fun (key, _) => return (← trustKey key) != some cwd
    let updated := Json.mkObj ((cwd.toString, toJson trusted) :: entries)
    commit
    FileIO.writeInPlace path.toString ((configFormat updated |>.pretty) ++ "\n").toUTF8 none

private def storedTrust (dir cwd : FilePath) : IO (Option Bool) := do
  let path := dir / "trust.json"
  let entries ← trustEntries path (← readConfig path)
  let decisions ← entries.filterMapM fun (key, value) => do
    let some decision := value.getBool?.toOption | return none
    return (← trustKey key).map (·, decision)
  let mut current := some cwd
  while let some path := current do
    let matchesPath := decisions.filter (·.1 == path)
    unless matchesPath.isEmpty do return some (matchesPath.all Prod.snd)
    current := path.parent.filter (· != path)
  return none

def userHome : IO (Option FilePath) := do
  let home := (← IO.getEnv "HOME").filter fun path =>
    (FilePath.mk path).isAbsolute && !path.contains '\x00'
  home.mapM (canonical ∘ FilePath.mk)

private def needsTrust (cwd : FilePath) : IO Bool := do
  for name in ["settings.json", "mcp.json", "extensions", "skills", "prompts", "themes", "SYSTEM.md", "APPEND_SYSTEM.md"] do
    if ← (cwd / ".pi" / name).pathExists then return true
  let home ← userHome
  let mut current := some cwd
  while let some path := current do
    if some path != home && (← (path / ".agents" / "skills").pathExists) then return true
    current := path.parent.filter (· != path)
  return false

/-- Package updates consult saved project trust unless the caller explicitly overrides it. -/
def packageTrust (dir cwd : FilePath) (override : Option Bool) (updating : Bool) : IO (Option Bool) := do
  if override.isSome then return override
  let saved ← storedTrust dir cwd
  if updating then return some (saved.getD false)
  if saved.isSome || (← needsTrust cwd) then return saved
  return some true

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

/--
A trusted project's root directory and settings. Only `mintAccess`, which `load` calls, makes one,
so project settings and project resource roots are reachable only when the project is trusted. The
constructor audit in the root module checks that `mintAccess` is the only code that uses `mk`.
-/
structure ProjectAccess where private mk ::
  root : FilePath
  settings : Json

/-- The project's root and settings if the project is trusted, `none` otherwise. -/
def projectInputs (trusted : Bool) (root : FilePath) (raw : Except ε Json) :
    Except ε (Option (FilePath × Json)) :=
  if trusted then raw.map fun settings => some (root, settings) else .ok none

theorem projectInputs_untrusted (root : FilePath) (raw : Except ε Json) :
    projectInputs false root raw = .ok none := rfl

/-- The project access for a trust decision: `none` unless the project is trusted. This is the
only code that makes a `ProjectAccess`. -/
private def mintAccess (trusted : Bool) (root : FilePath) (raw : Except ε Json) :
    Except ε (Option ProjectAccess) :=
  (projectInputs trusted root raw).map fun inputs =>
    inputs.map fun (root, settings) => ProjectAccess.mk root settings

theorem mintAccess_untrusted (root : FilePath) (raw : Except ε Json) :
    mintAccess false root raw = .ok none := rfl

/-- The settings of a trusted project, or `{}` without one. -/
def projectSettings (project : Option ProjectAccess) : Json :=
  (project.map (·.settings)).getD (Json.mkObj [])

/-- The settings that come from the global layer and, when trusted, the project layer. -/
structure Resolved where
  shellPath : Option String := none
  shellCommandPrefix : Option String := none
  defaultProvider : Option String := none
  defaultModel : Option String := none
  defaultThinkingLevel : Option String := none
  compaction : Array Json := #[]
  steeringMode : Agent.QueueMode := .oneAtATime
  followUpMode : Agent.QueueMode := .oneAtATime
  tools : Array ToolDeclaration := #[]

/-- Combine the global settings with the project settings, which win where both are set.
Private: `load` is the only caller, and it passes project settings only from a
`ProjectAccess`. -/
private def resolve (global : Json) (project : Option Json) : Except String Resolved := do
  let project := project.getD (Json.mkObj [])
  let setting (key : String) :=
    (project.getObjValAs? String key).toOption.or (global.getObjValAs? String key).toOption
  let shellSetting (key : String) : Except String (Option String) := do
    let value := (project.getObjVal? key).toOption.or (global.getObjVal? key).toOption
    match value with
    | none | some .null => return none
    | some value =>
      let .ok value := value.getStr? | throw s!"Expected a string for {key}"
      return some value
  let queueMode (value : Option String) : Agent.QueueMode := if value == some "all" then .all else .oneAtATime
  let mut names := Tools.defaultNames
  for layer in [global, project] do
    if let .ok entries := layer.getObjValAs? (Array String) "defaultTools" then
      names := applyTools names entries
  return {
    shellPath := ← shellSetting "shellPath"
    shellCommandPrefix := ← shellSetting "shellCommandPrefix"
    defaultProvider := setting "defaultProvider"
    defaultModel := setting "defaultModel"
    defaultThinkingLevel := setting "defaultThinkingLevel"
    compaction := #[global, project].filterMap fun value => (value.getObjVal? "compaction").toOption
    steeringMode := queueMode ((setting "steeringMode").or (setting "queueMode"))
    followUpMode := queueMode (setting "followUpMode")
    tools := names.filterMap Tools.declaration }

structure Config extends Resolved where
  global : Json := Json.mkObj []
  /-- Present only when the project is trusted. -/
  project : Option ProjectAccess := none
  askToTrust : Bool := false
  sessionDir : Option String := none

def Config.projectTrusted (config : Config) : Bool := config.project.isSome

def load (dir cwd : FilePath) (override : Option Bool := none) : IO Config := do
  let cwd ← canonical cwd
  let global ← readConfig (dir / "settings.json")
  let startupProject ← (readConfig (cwd / ".pi" / "settings.json")).toBaseIO
  let decision ← if override.isSome then pure override else storedTrust dir cwd
  let decision := decision.or (match (global.getObjValAs? String "defaultProjectTrust").toOption with
    | some "always" => some true
    | some "never" => some false
    | _ => none)
  let trusted := decision.getD false
  let askToTrust ← if decision.isNone then needsTrust cwd else pure false
  let project ← IO.ofExcept (mintAccess trusted cwd startupProject)
  let resolved ← IO.ofExcept (resolve global (project.map (·.settings)))
  return {
    toResolved := resolved
    global
    project
    askToTrust
    -- Like Pi, `sessionDir` is read from the project settings whether or not they are trusted.
    sessionDir := (startupProject.toOption.bind fun value =>
      (value.getObjValAs? String "sessionDir").toOption).or (global.getObjValAs? String "sessionDir").toOption }

def sessionDirectory (config : Config) (cwd : FilePath) (explicit : Option String) : IO (Option FilePath) := do
  let env ← IO.getEnv "PI_CODING_AGENT_SESSION_DIR"
  let path := (explicit.filter (! ·.isEmpty)).or ((env.filter (! ·.isEmpty)).or (config.sessionDir.filter (! ·.isEmpty)))
  path.mapM (Tools.absolutePath cwd)

end LeanPi.Settings
