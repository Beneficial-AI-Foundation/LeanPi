import CODE.LeanPi.Prompt
import CODE.LeanPi.Templates
import CODE.LeanPi.Session
import CODE.LeanPi.InteractiveModels
import CODE.LeanPi.Terminal

namespace LeanPi.AgentPrint
open Lean System

structure Args where
  mode : String := "interactive"
  continued : Bool := false
  resume : Bool := false
  persist : Bool := true
  session : Option FilePath := none
  sessionDir : Option String := none
  sessionName : Option String := none
  model : Option String := none
  provider : Option String := none
  thinking : Option String := none
  resourceTrust : Option Bool := none
  theme : Option String := none
  text : List String := []

private def validate (opts : Args) : Except String Args :=
  if !opts.persist && (opts.continued || opts.resume || opts.session.isSome) then
    .error "--no-session cannot be combined with session selection"
  else if opts.thinking.any (fun level => !["off", "minimal", "low", "medium", "high", "xhigh", "max"].contains level) then
    .error "Unknown thinking level"
  else if opts.sessionName.any (·.trimAscii.isEmpty) then
    .error "Session name cannot be empty"
  else .ok { opts with text := opts.text.reverse }

def arguments : List String → Args → Except String Args
  | [], opts => validate opts
  | "-p" :: rest, opts | "--print" :: rest, opts =>
      arguments rest (if opts.mode == "interactive" then { opts with mode := "text" } else opts)
  | "--mode" :: mode :: rest, opts => if ["text", "json", "rpc"].contains mode then
      arguments rest { opts with mode } else .error s!"Unknown mode {mode}"
  | "-c" :: rest, opts | "--continue" :: rest, opts =>
      arguments rest { opts with continued := true }
  | "-r" :: rest, opts | "--resume" :: rest, opts =>
      arguments rest { opts with resume := true }
  | "--no-session" :: rest, opts => arguments rest { opts with persist := false }
  | "--session" :: path :: rest, opts => arguments rest { opts with session := some ⟨path⟩ }
  | "--session-dir" :: path :: rest, opts => arguments rest { opts with sessionDir := some path }
  | "--name" :: name :: rest, opts => arguments rest { opts with sessionName := some name.trimAscii.toString }
  | "--model" :: model :: rest, opts => arguments rest { opts with model := some model }
  | "--provider" :: provider :: rest, opts => arguments rest { opts with provider := some provider }
  | "--thinking" :: level :: rest, opts => arguments rest { opts with thinking := some level }
  | "--approve" :: rest, opts | "-a" :: rest, opts =>
      arguments rest { opts with resourceTrust := some true }
  | "--no-approve" :: rest, opts | "-na" :: rest, opts =>
      arguments rest { opts with resourceTrust := some false }
  | "--use-theme" :: theme :: rest, opts => arguments rest { opts with theme := some theme }
  | "--" :: rest, opts => validate { opts with text := rest.reverse ++ opts.text }
  | arg :: rest, opts => if arg.startsWith "-" then .error s!"Unknown or incomplete option {arg}"
    else arguments rest { opts with text := arg :: opts.text }

def Args.sessionDirectory (opts : Args) (dir cwd : FilePath) (settings : Settings.Config) : IO FilePath := do
  return (← Settings.sessionDirectory settings cwd opts.sessionDir).getD (Session.directory dir cwd)

def Args.nameSession (opts : Args) (saved : Session.State) : IO Session.State :=
  opts.sessionName.elim (pure saved) fun name =>
    Session.append saved (Json.mkObj [("type", toJson "session_info"), ("name", toJson name)])

private def loadSession (opts : Args) (dir cwd : FilePath) (overrideDir : Option FilePath) : IO Session.State := do
  if let some path := opts.session then return ← Session.load path overrideDir
  if opts.resume && (← (← IO.getStdin).isTty) then
    let recent ← Session.pathsForCwd dir cwd
    unless recent.isEmpty do
      let stderr ← IO.getStderr
      for i in [:recent.size] do
        stderr.putStrLn s!"{i + 1}. {recent[i]!.fileName.getD ""}"
      stderr.putStr "Session number (Enter to cancel): "
      stderr.flush
      let input := (← (← IO.getStdin).getLine).trimAscii.toString
      if input.isEmpty then throw (IO.userError "No session selected")
      let some index := input.toNat? | throw (IO.userError "Invalid session number")
      if index == 0 || index > recent.size then throw (IO.userError "Invalid session number")
      return ← Session.loadForCwd recent[index - 1]! cwd overrideDir
  if opts.continued || opts.resume then
    if let some session ← Session.latest dir cwd then return session
  Session.create cwd (if opts.persist then some dir else none)

private def execute (opts : Args) (extensions : Array Extension) : IO UInt32 := do
  let dir ← Settings.agentDir
  let cwd ← IO.Process.getCurrentDir
  let startup ← Settings.load dir cwd opts.resourceTrust
  let overrideDir ← Settings.sessionDirectory startup cwd opts.sessionDir
  let mut saved ← opts.nameSession (← loadSession opts (overrideDir.getD (Session.directory dir cwd)) cwd overrideDir)
  let targetCwd ← if opts.session.isSome then
      Tools.absolutePath cwd ((saved.header.getObjValAs? String "cwd").toOption.getD cwd.toString)
    else pure cwd
  let settings ← if targetCwd == cwd then pure startup else Settings.load dir targetCwd opts.resourceTrust
  let cwd := targetCwd
  let resources ← Templates.discover dir cwd settings
  for warning in resources.warnings do IO.eprintln warning
  let reason := if opts.continued || opts.resume || opts.session.isSome then
    Extension.SessionStartReason.resume else .startup
  Extension.startSession extensions cwd saved.path reason
  let mut prompt := String.intercalate " " opts.text
  if let some (command, args) := Extension.findCommand (Extension.commandsFor extensions) prompt then
    let some submitted ← Extension.runCommand command args IO.println | return 0
    prompt := submitted
  let tools := Extension.declarations extensions settings.tools
  let stored := Session.selectedModel saved
  let model ← Interactive.chooseModel opts.provider opts.model settings (← Interactive.loadModels dir) stored
  let some transport := model.transport | throw (IO.userError "Unsupported model API")
  let provider := { transport with streamContext := some model.stream }
  let history ← IO.ofExcept (Session.messages saved)
  unless stored == some (model.provider, model.id) do
    saved ← Session.append saved (Json.mkObj [("type", toJson "model_change"),
      ("provider", toJson model.provider), ("modelId", toJson model.id)])
  let parts ← Prompt.sections dir cwd tools settings.project resources.skills
  if let some message ← Prompt.update history parts tools then
    saved ← Session.appendMessage saved (.system message)
  let thinking := model.clamp ((opts.thinking.or ((Session.selectedThinking saved).or settings.defaultThinkingLevel)).getD "off")
  let request ← model.request thinking (Prompt.render parts) history tools
  let session ← IO.mkRef saved
  let queue ← Agent.Queues.create
  let onKey (key : Terminal.Key) : IO Unit := do
    if key == .escape || key == .control 3 then queue.abort
  Terminal.withKeys onKey do
    let stdout ← IO.getStdout
    let stderr ← IO.getStderr
    let wrote ← IO.mkRef false
    let result ← Agent.run {
      provider
      providerName := model.provider
      cwd
      request
      extensions
      shellPath := settings.shellPath
      shellCommandPrefix := settings.shellCommandPrefix
      steeringMode := settings.steeringMode
      followUpMode := settings.followUpMode
      expandPrompt := resources.expand
      cancelled := Terminal.interrupted } queue prompt fun event => do
        match event with
        | .textDelta _ delta _ =>
          stdout.putStr delta
          stdout.flush
          wrote.set true
        | .messageEnd message =>
          session.set (← Session.appendMessage (← session.get) message)
        | .error message =>
          stderr.putStrLn (message.errorMessage.getD "Model request failed")
        | _ => pure ()
    if ← wrote.get then stdout.putStrLn ""
    return match result.stopReason with
      | .aborted => 130
      | .error | .deferred => 1
      | _ => 0

def run (opts : Args) (extensions : Array Extension := #[]) : IO UInt32 := do
  if opts.text.isEmpty then
    (← IO.getStderr).putStrLn "Specify a prompt for -p"
    return 2
  try execute opts extensions catch error =>
    (← IO.getStderr).putStrLn error.toString
    return 1

end LeanPi.AgentPrint
