import CODE.LeanPi.Terminal
import CODE.LeanPi.OAuth
import CODE.LeanPi.Templates
import CODE.LeanPi.Tui.Input
import CODE.LeanPi.Tui.Completion
import CODE.LeanPi.Extensions
import Std.Sync.Mutex

namespace LeanPi.Interactive
open Tui

structure SessionInfo where
  id : String := ""
  name : String := ""
  model : String := ""
  modelId : String := ""
  modelName : String := ""
  provider : String := ""
  reasoning : Bool := false
  thinking : String := ""
  cwd : Option System.FilePath := none
  contextWindow : Option Nat := none
  contextTokens : Option Nat := none
  editorContextTokens : Option Nat := none
  contextApproximate : Bool := false
  autoCompact : Bool := true
  subscription : Bool := false
  deriving Inhabited

inductive Event where
  | agent (event : AgentEvent)
  | toolResult (result : ToolResultMessage)
  | status (text : String)

/-- The UI runs one submission at a time on a worker task. A submission emits partial
messages, completed messages and tool results in order, then returns. The cancellation
predicate is already set when the UI calls abort. Session operations run while idle. -/
structure Agent where
  commands : Array Extension.Command := #[]
  extensions : Array Extension := #[]
  submit : String → (Event → IO Unit) → BaseIO Bool → IO Unit
  models : IO (Array Choice)
  switchModel : String → IO Unit
  newSession : IO Unit
  sessionInfo : IO SessionInfo
  abort : IO Unit := pure ()
  messages : IO (Array Message) := pure #[]
  sessions : IO (Array Choice) := pure #[]
  resume : String → IO Unit := fun _ => pure ()
  tree : IO (Array Choice) := pure #[]
  navigate : String → IO Unit := fun _ => pure ()
  nameSession : String → IO Unit := fun _ => throw (IO.userError "Renaming is unavailable")
  thinkingLevels : IO (Array String) := pure #["off"]
  setThinking : String → IO Unit := fun _ => pure ()
  forks : IO (Array Choice) := pure #[]
  fork : String → IO String := fun _ => pure ""
  compact : Option (String → (Event → IO Unit) → BaseIO Bool → IO Unit) := none
  enqueue : Option (Bool → String → IO Unit) := none
  nextPrompt : IO (Option String) := pure none
  clearPending : IO Unit := pure ()
  clipboard : Option (String → IO Unit) := none
  resources : Option (IO Templates.Catalog) := none
  reloadResources : Option Bool → (startupTrust : Bool) → IO Unit := fun _ _ => pure ()

private def commandTable : Array Choice :=
  #[
    ("/help", "Show commands"), ("/hotkeys", "Show active keyboard shortcuts"),
    ("/model", "Select a model"), ("/new", "Start a new session"),
    ("/resume", "Resume another session"), ("/tree", "Navigate the session tree"),
    ("/name", "Show or set the session name"), ("/session", "Show session information"),
    ("/settings", "Open settings"), ("/copy", "Copy the last assistant message"),
    ("/export", "Export the session"), ("/reload", "Reload skills, prompts, themes and keybindings"),
    ("/quit", "Quit LeanPi"), ("/fork", "Fork a session"), ("/clone", "Clone a session"),
    ("/thinking", "Set the thinking level"), ("/compact", "Compact the context"),
    ("/scoped-models", "Configure model cycling"), ("/import", "Import a session"),
    ("/login", "Add provider authentication"), ("/logout", "Remove provider authentication"),
    ("/llama", "Manage llama.cpp models"), ("/mcp", "Manage MCP servers"),
    ("/trust", "Manage project trust"), ("/share", "Share the session"),
    ("/bug", "Prepare a bug report"), ("/changelog", "Show changelog entries")
  ].map fun (id, description) => { id, label := id ++ "  " ++ description }

private inductive TrustMenu where
  | startup | question | management
  deriving BEq

private inductive OverlayKind where
  | model | resume (startup : Bool) | tree | fork | thinking | settings | theme | lightTheme
  | darkTheme (light : String) | trust (mode : TrustMenu) | help | info
  deriving BEq

private structure Overlay where
  kind : OverlayKind
  menu : Menu

private inductive Pending where
  | event (value : Event)
  | finished (error : Option String)

private structure State where
  config : Config
  resources : Templates.Catalog
  cwd : System.FilePath
  info : SessionInfo
  columns : Nat := 80
  rows : Nat := 24
  editor : Editor := {}
  transcript : Transcript := {}
  overlay : Option Overlay := none
  completion : Option Completion := none
  status : String := ""
  scroll : Nat := 0
  expanded : Bool := false
  running : Bool := false
  compacting : Bool := false
  cancelling : Bool := false
  lastCtrlC : Option Nat := none
  lastEscape : Option Nat := none
  quit : Bool := false
  login : Option String := none
  initialPrompt : String := ""
  extensionCommands : Array Extension.Command := #[]
  extensions : Array Extension := #[]
  extensionStatuses : Array (String × String) := #[]

private def push (queue : Std.Mutex (Array Pending)) (event : Pending) : BaseIO Unit :=
  queue.atomically (modify (·.push event))

private structure Work where
  queue : Std.Mutex (Array Pending)
  cancelled : Std.Mutex Bool
  task : IO.Ref (Option (Task (Except IO.Error Unit)))
  extensionStatuses : IO.Ref (Std.Mutex (Array (String × String)))

private def Work.resetExtensionStatuses (work : Work) : BaseIO Unit := do
  -- Outstanding callbacks retain the old map.
  work.extensionStatuses.set (← Std.Mutex.new #[])

private def start (work : Work) (action : (Event → IO Unit) → BaseIO Bool → IO Unit) : IO Unit := do
  let { queue, cancelled, task, .. } := work
  cancelled.atomically (set false)
  task.set (some (← IO.asTask (prio := .dedicated) do
    let error ← try
      action (fun value => do push queue (.event value)) (cancelled.atomically get)
      pure none
    catch e => pure (some e.toString)
    push queue (.finished error)))

private def event (state : State) (data : Pending) : State :=
  match data with
  | .finished error =>
    { state with
      running := false, compacting := false, cancelling := false
      transcript.partialMessage := none, transcript.toolOutput := {}
      status := if state.cancelling then "Request aborted" else error.getD state.status }
  | .event (.status text) => { state with status := text }
  | .event (.toolResult result) => { state with transcript := state.transcript.append (.toolResult result) }
  | .event (.agent (.messageEnd message)) =>
    let transcript := state.transcript.append message
    let transcript := match message with
      | .assistant _ => { transcript with partialMessage := none }
      | _ => transcript
    let status := match message with
      | .user _ => if ["Follow-up queued", "Steering message queued"].contains state.status then "" else state.status
      | _ => state.status
    { state with transcript, status }
  | .event (.agent (.error message)) =>
    { state with
      status := message.errorMessage.getD "Agent request failed" }
  | .event (.agent (.toolExecutionStart call)) =>
    { state with transcript.toolOutput := state.transcript.toolOutput.insert call.id "" }
  | .event (.agent (.toolExecutionUpdate call delta)) =>
    let output := (state.transcript.toolOutput[call.id]?.getD "") ++ delta
    { state with transcript.toolOutput := state.transcript.toolOutput.insert call.id ((output.takeEnd 50000).toString) }
  | .event (.agent (.toolExecutionEnd call _)) =>
    { state with transcript.toolOutput := state.transcript.toolOutput.erase call.id }
  | .event (.agent update) =>
    let partialMessage := match update with
      | .start m | .textStart _ m | .textDelta _ _ m | .textEnd _ _ m
      | .thinkingStart _ m | .thinkingDelta _ _ m | .thinkingEnd _ _ m
      | .toolCallStart _ m | .toolCallDelta _ _ m | .toolCallEnd _ _ m => some m
      | _ => state.transcript.partialMessage
    { state with transcript.partialMessage := partialMessage }

private def showMenu (state : State) (kind : OverlayKind) (title : String)
    (choices : Array Choice) (query : String := "") (selectedId : String := "") : State :=
  let menu : Menu := { title, choices, query }
  let selected := (menu.filtered.findIdx? (·.id == selectedId)).getD 0
  { state with overlay := some { kind, menu := { menu with selected } }, completion := none }

private def choices (options : Array String) : Array Choice :=
  options.map fun id => { id, label := id }

private def resourcesFor (agent : Agent) (cwd : System.FilePath) (trust : Option Bool := none) :
    IO Templates.Catalog :=
  agent.resources.getD (do
    let dir ← Settings.agentDir
    Templates.discover dir cwd (← Settings.load dir cwd trust))

private def loadExtensions (agent : Agent) (state : State) : IO State := do
  let extensions := agent.extensions ++ (← Extensions.forEditor state.resources.paths)
  let extensionCommands := agent.commands ++ (Extension.commandsFor extensions).filter (fun command =>
    !agent.commands.any (·.name == command.name))
  return { state with extensions, extensionCommands }

private def reloadEditor (agent : Agent) (state : State) : IO State := do
  loadExtensions agent { state with config := ← loadConfig state.resources.paths }

private def trustMenu (state : State) (mode : TrustMenu) : State :=
  showMenu state (.trust mode) "Trust project folder to load its Pi resources?" #[
    { id := "yes", label := "Trust" },
    { id := "session", label := "Trust (this session only)" },
    { id := "no", label := "Do not trust" }] "" "no"

private def commands (state : State) : Array Choice := Id.run do
  let mut commands := commandTable
  for command in state.extensionCommands do
    let id := "/" ++ command.name
    unless commands.any (·.id == id) do
      commands := commands.push { id, label := id ++ "  " ++ command.description }
  if (state.resources.paths.setting "enableSkillCommands").getD true then
    commands := commands ++ state.resources.skills.map fun skill =>
      let id := "/skill:" ++ skill.name
      { id, label := id ++ "  " ++ skill.description }
  for template in state.resources.templates do
    let id := "/" ++ template.name
    unless commands.any (·.id == id) do
      let hint := if template.hint.isEmpty then "" else " " ++ template.hint
      commands := commands.push { id, label := id ++ hint ++ "  " ++ template.description }
  return commands

private def resourceDiagnostics (state : State) : State :=
  let warnings := state.resources.warnings ++ state.config.warnings
  if warnings.isEmpty then { state with status := "Configuration reloaded" }
  else
    let lines := warnings.flatMap fun warning => (warning.splitOn "\n").toArray.filter (!·.isEmpty)
    showMenu { state with status := "Configuration reloaded with warnings" } .info "Resource warnings" (choices lines)

private def settingsMenu (state : State) : State :=
  showMenu state .settings "Settings" #[
    { id := "theme", label := "Theme · " ++ state.config.theme },
    { id := "thinking", label := "Hide thinking · " ++ (if state.config.hideThinking then "yes" else "no") }]

private def refreshSessionView (agent : Agent) (state : State) : IO State := do
  let info ← agent.sessionInfo
  return { state with
    info, cwd := info.cwd.getD state.cwd
    transcript := Transcript.ofMessages (← agent.messages), scroll := 0 }

private def updateSession (agent : Agent) (state : State) (startup : Bool := false) : IO State := do
  let updated ← refreshSessionView agent state
  let resources ← resourcesFor agent updated.cwd
  let updated := { updated with resources }
  let updated ← if updated.cwd == state.cwd then loadExtensions agent updated else reloadEditor agent updated
  return if resources.paths.askToTrust then trustMenu updated (if startup then .startup else .question) else updated

private def sessionLines (state : State) : Array String :=
  let (tokens, cost, _) := state.transcript.used
  #[
    "ID: " ++ (if state.info.id.isEmpty then "—" else state.info.id),
    "Name: " ++ (if state.info.name.isEmpty then "—" else state.info.name),
    "Messages: " ++ toString state.transcript.messages.size,
    "Tokens: " ++ toString tokens, "Cost: $" ++ toString cost]

private def copyReply (agent : Agent) (stdout : IO.FS.Stream) (state : State) : IO State := do
  let some text := state.transcript.lastReply | return { state with status := "No assistant message to copy" }
  if let some clipboard := agent.clipboard then
    clipboard text
    return { state with status := "Copied last assistant message" }
  -- OSC 52 payloads are base64 so assistant text cannot end the terminal control string.
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8
  let bytes := text.toUTF8
  let mut encoded := ByteArray.empty
  for start in [0:bytes.size:3] do
    let value := bytes[start]!.toNat * 65536 + (bytes[start + 1]?.getD 0).toNat * 256 +
      (bytes[start + 2]?.getD 0).toNat
    for i in [:4] do
      encoded := encoded.push (if start + i > bytes.size then '='.toNat.toUInt8
        else alphabet[(value / (64 ^ (3 - i))) % 64]!)
  Input.write stdout ("\x1b]52;c;" ++ String.fromUTF8Lossy encoded ++ "\x07")
  return { state with status := "Copied last assistant message" }

private def switchModel (agent : Agent) (state : State) (id : String) : IO State := do
  agent.switchModel id
  return { state with info := ← agent.sessionInfo }

private def treeMenu (agent : Agent) (state : State) : IO State := do
  return showMenu state .tree "Session tree" (← agent.tree)

private def switchThinking (agent : Agent) (state : State) (level : String) : IO State := do
  agent.setThinking level
  return { state with info := ← agent.sessionInfo }

/-- The commands refused while a request or compaction runs. Every command that changes the
session is one of them, so while the worker task runs it is the only writer of the session. -/
def busyCommands : Array String :=
  #["/new", "/resume", "/tree", "/model", "/name", "/fork", "/thinking",
    "/compact", "/login", "/logout", "/reload", "/trust"]

/-- Whether `cmd` must wait: a request or compaction is running and `cmd` is in `gate`. -/
def refusedWhileRunning (running : Bool) (cmd : String) (gate : Array String := busyCommands) : Bool :=
  running && gate.contains cmd

private def command (agent : Agent) (work : Work) (stdout : IO.FS.Stream) (state : State) (text : String) : IO State := do
  let cmd : String := (text.takeWhile (fun c : Char => !c.isWhitespace)).toString
  let args : String := (text.drop cmd.length).trimAscii.toString
  if refusedWhileRunning state.running cmd then
    return { state with status := "Wait for the current request or press Escape to abort" }
  match cmd with
  | "/quit" => return { state with quit := true }
  | "/help" => return showMenu state .help "Commands" (commands state)
  | "/hotkeys" =>
    let keys := state.config.bindings.filterMap fun (id, keys) =>
      if keys.isEmpty then none else some (id ++ "  " ++ String.intercalate ", " keys.toList)
    return showMenu state .info "Keyboard shortcuts" (choices keys)
  | "/settings" => return settingsMenu state
  | "/session" => return showMenu state .info "Session" (choices (sessionLines state))
  | "/tree" => treeMenu agent state
  | "/fork" =>
    let forks ← agent.forks
    if forks.isEmpty then return { state with status := "No messages to fork from" }
    return showMenu state .fork "Fork from prompt" forks
  | "/resume" => return showMenu state (.resume false) "Resume session" (← agent.sessions)
  | "/new" =>
    agent.newSession
    work.resetExtensionStatuses
    updateSession agent { state with status := "Started a new session" }
  | "/model" =>
    let models ← agent.models
    if models.any (·.id == args) then return ← switchModel agent state args
    let candidates := models.filter fun model => String.intercalate "/" ((model.id.splitOn "/").drop 1) == args
    if let #[model] := candidates then return ← switchModel agent state model.id
    return showMenu state .model "Select model" models args state.info.model
  | "/name" =>
    if args.isEmpty then
      return { state with status := if state.info.name.isEmpty then "Session has no name" else state.info.name }
    agent.nameSession args
    return { state with info := ← agent.sessionInfo, status := "Session renamed" }
  | "/thinking" =>
    let levels ← agent.thinkingLevels
    if levels.contains args then switchThinking agent state args
    else return showMenu state .thinking "Thinking level" (choices levels) args state.info.thinking
  | "/compact" =>
    let some compact := agent.compact | return { state with status := "Compaction is unavailable" }
    start work (compact args)
    return { state with running := true, compacting := true, status := "Compacting · Esc to abort", scroll := 0 }
  | "/copy" => copyReply agent stdout state
  | "/login" | "/logout" =>
    let provider := if args.isEmpty then OAuth.providerId else args
    unless OAuth.isProvider provider do
      return { state with status := s!"Usage {cmd} openai-codex[-N]" }
    if cmd == "/login" then return { state with login := some provider }
    try
      OAuth.logout provider
      return { state with status := s!"Signed out of {OAuth.displayName provider}" }
    catch e => return { state with status := e.toString }
  | "/reload" =>
    agent.reloadResources none false
    work.resetExtensionStatuses
    let resources ← resourcesFor agent state.cwd
    return resourceDiagnostics (← reloadEditor agent { state with resources, info := ← agent.sessionInfo })
  | "/trust" => return trustMenu state .management
  | _ =>
    let status := if commandTable.any (·.id == cmd) then cmd ++ " is unavailable"
      else "Unknown command · " ++ cmd
    return { state with status }

private def submitInput (agent : Agent) (work : Work) (state : State) (text : String)
    (followUp : Bool := false) : IO State := do
  let status ← IO.mkRef state.status
  let statuses ← work.extensionStatuses.get
  let setStatus (key : String) (value : Option String) : IO Unit :=
    statuses.atomically <| modify fun entries =>
      match value.map Renderer.styledLine, entries.findIdx? (·.1 == key) with
      | some text, some i => entries.set! i (key, text)
      | some text, none => entries.push (key, text)
      | none, _ => entries.filter (·.1 != key)
  let prompt ← match Extension.findCommand state.extensionCommands text with
    | none => pure (some text)
    | some (command, args) => Extension.runCommand command args status.set setStatus
  let state := { state with status := ← status.get }
  let some prompt := prompt | return state
  if state.running then
    if state.compacting || state.cancelling then return state
    let some enqueue := agent.enqueue | return { state with status := "A request is running" }
    enqueue followUp prompt
    return { state with status := if followUp then "Follow-up queued" else "Steering message queued" }
  start work (agent.submit prompt)
  return { state with running := true }

private def selectTheme (state : State) (name : String) : IO State := do
  let palette ← loadTheme state.config.themes name
  saveTheme state.config.dir name
  return settingsMenu { state with config.theme := name, config.palette := palette }

private def useChoice (agent : Agent) (work : Work) (state : State) (kind : OverlayKind)
    (choice : Choice) : IO State := do
  let state := { state with overlay := none }
  match kind with
  | .model => switchModel agent state choice.id
  | .thinking => switchThinking agent state choice.id
  | .resume startup =>
    agent.resume choice.id
    work.resetExtensionStatuses
    updateSession agent { state with status := "Resumed session" } startup
  | .tree =>
    agent.navigate choice.id
    refreshSessionView agent state
  | .fork =>
    let prompt ← agent.fork choice.id
    work.resetExtensionStatuses
    updateSession agent { state with editor := state.editor.clear.insert prompt, status := "Forked to new session" }
  | .settings =>
    if choice.id == "theme" then
      let names := themeNames state.config.themes
      let automatic : Choice := { id := "/", label := "Automatic (choose light and dark themes)" }
      let selected := if state.config.theme.contains '/' then "/" else state.config.theme
      return showMenu state .theme "Theme" ((choices names).push automatic) "" selected
    return settingsMenu { state with config.hideThinking := !state.config.hideThinking }
  | .theme =>
    if choice.id == "/" then
      return showMenu state .lightTheme "Light appearance theme" (choices (themeNames state.config.themes)) "" "light"
    selectTheme state choice.id
  | .lightTheme =>
    return showMenu state (.darkTheme choice.id) "Dark appearance theme"
      (choices (themeNames state.config.themes)) "" "dark"
  | .darkTheme day => selectTheme state (day ++ "/" ++ choice.id)
  | .trust mode =>
    let trusted := choice.id == "yes" || choice.id == "session"
    if choice.id == "yes" || choice.id == "no" then
      let paths := state.resources.paths
      Settings.setProjectTrust paths.dir paths.cwd trusted
    agent.reloadResources (some trusted) (mode == .startup)
    work.resetExtensionStatuses
    let resources ← resourcesFor agent state.cwd (some trusted)
    let updated ← reloadEditor agent { state with resources, info := ← agent.sessionInfo, initialPrompt := "" }
    let updated := resourceDiagnostics updated
    let updated := { updated with status := if trusted then "Project resources loaded" else "Project resources disabled" }
    if state.initialPrompt.isEmpty then return updated
    submitInput agent work updated state.initialPrompt
  | .help => return { state with editor := state.editor.insert (choice.id ++ " ") }
  | .info => return state

private def selectKey (state : State) (menu : Menu) (key : String) : Option Menu :=
  let binding := state.config.bindings.matches key
  if binding "tui.select.up" then some (menu.move false 1)
  else if binding "tui.select.down" then some (menu.move true 1)
  else if binding "tui.select.pageUp" then some (menu.move false (max 2 (state.rows / 3)))
  else if binding "tui.select.pageDown" then some (menu.move true (max 2 (state.rows / 3)))
  else none

private def queryAppend (menu : Menu) (name text : String) : Menu :=
  if name == "backspace" then { menu with query := (menu.query.dropEnd 1).toString, selected := 0 }
  else if !text.isEmpty then { menu with query := menu.query ++ Renderer.plain text, selected := 0 }
  else menu

private def refreshCompletion (state : State) : IO State :=
  return { state with completion := ← complete state.editor state.cwd (commands state) }

private def handleKey (agent : Agent) (work : Work)
    (stdout : IO.FS.Stream) (state : State) (key : Input.Key) : IO State := do
  let binding := fun name => state.config.bindings.matches name
  let .press name text := key |
    match key with
    | .eof => return { state with quit := true }
    | .paste text =>
      if let some overlay := state.overlay then
        return { state with overlay := some { overlay with menu := queryAppend overlay.menu "" text } }
      return { state with editor := state.editor.insert text, completion := none }
    | _ => return state
  let binding := binding name
  if let some overlay := state.overlay then
    if binding "tui.select.cancel" then
      if let .trust mode := overlay.kind then
        if mode != .management then return ← useChoice agent work state overlay.kind { id := "skip", label := "" }
      return { state with overlay := none }
    if binding "tui.select.confirm" then
      if let some choice := overlay.menu.current then return ← useChoice agent work state overlay.kind choice
      return state
    let menu := (selectKey state overlay.menu name).getD (queryAppend overlay.menu name text)
    return { state with overlay := some { overlay with menu } }
  if let some completion := state.completion then
    if binding "tui.select.cancel" && !binding "app.clear" then return { state with completion := none }
    if let some menu := selectKey state completion.menu name then
      return { state with completion := some { completion with menu } }
    let exact := (commands state).any (·.id == state.editor.value)
    let confirm := binding "tui.select.confirm" && (completion.file || !exact || completion.menu.selected != 0)
    if (binding "tui.input.tab" || confirm) then
      if let some choice := completion.menu.current then
        return { state with editor := completion.apply choice state.editor, completion := none }
  if binding "app.interrupt" then
    if state.running then
      work.cancelled.atomically (set true)
      agent.clearPending
      agent.abort
      return { state with cancelling := true, status := "Aborting…" }
    if state.editor.value.trimAscii.isEmpty && state.config.doubleEscape then
      let now ← IO.monoMsNow
      if state.lastEscape.any (fun last => now - last < 500) then
        return ← treeMenu agent { state with lastEscape := none }
      return { state with lastEscape := some now }
    return state
  if binding "app.clear" then
    let now ← IO.monoMsNow
    let quit := state.lastCtrlC.any (fun last => now - last < 500)
    return { state with quit, editor := state.editor.clear, lastCtrlC := some now, completion := none }
  if binding "app.exit" && state.editor.text.isEmpty then return { state with quit := true }
  if binding "tui.editor.historyPrevious" || binding "tui.editor.historyNext" then
    return { state with editor := state.editor.browse (binding "tui.editor.historyPrevious"), completion := none }
  if binding "app.tools.expand" then return { state with expanded := !state.expanded }
  if binding "app.thinking.toggle" then return { state with config.hideThinking := !state.config.hideThinking }
  if binding "app.message.copy" then return ← copyReply agent stdout state
  let shortcut := if binding "app.session.new" then "/new"
    else if binding "app.session.tree" then "/tree"
    else if binding "app.session.fork" then "/fork"
    else if binding "app.session.resume" then "/resume"
    else if binding "app.model.select" then "/model" else ""
  if !shortcut.isEmpty then return ← command agent work stdout state shortcut
  if !state.running && binding "app.thinking.cycle" then
    let levels ← agent.thinkingLevels
    if levels.isEmpty then return state
    let current := (levels.findIdx? (· == state.info.thinking)).getD 0
    return ← switchThinking agent state levels[(current + 1) % levels.size]!
  if !state.running && (binding "app.model.cycleForward" || binding "app.model.cycleBackward") then
    let models ← agent.models
    if models.isEmpty then return state
    let current := (models.findIdx? (·.id == state.info.model)).getD 0
    let step := if binding "app.model.cycleForward" then 1 else models.size - 1
    return ← switchModel agent state models[(current + step) % models.size]!.id
  let page := max 1 (state.rows - 6)
  let scrollBy := if binding "tui.altScreen.pageUp" || binding "tui.altScreen.pageDown" then page
    else if binding "tui.altScreen.halfPageUp" || binding "tui.altScreen.halfPageDown" then max 1 (page / 2)
    else if binding "tui.altScreen.lineUp" || binding "tui.altScreen.lineDown" then 1 else 0
  if scrollBy != 0 then
    let up := binding "tui.altScreen.pageUp" || binding "tui.altScreen.halfPageUp" || binding "tui.altScreen.lineUp"
    let total := (state.transcript.lines state.config.palette state.columns state.expanded state.config.hideThinking).size
    return { state with scroll := if up then min total (state.scroll + scrollBy) else state.scroll - scrollBy }
  if binding "tui.altScreen.top" then
    let total := (state.transcript.lines state.config.palette state.columns state.expanded state.config.hideThinking).size
    return { state with scroll := total }
  if binding "tui.altScreen.bottom" then return { state with scroll := 0 }
  let followUp := binding "app.message.followUp"
  if (binding "tui.input.submit" || followUp) && state.editor.jump.isNone then
    let prompt := state.editor.value.trimAscii.toString
    if prompt.isEmpty then return state
    let first := (prompt.takeWhile (fun c : Char => !c.isWhitespace)).toString
    if commandTable.any (·.id == first) then
      let state := { state with editor := state.editor.submitted prompt, completion := none, status := "" }
      return ← command agent work stdout state prompt
    if state.running && (state.compacting || state.cancelling) then return state
    let cleared := { state with editor := state.editor.submitted prompt, completion := none, scroll := 0, status := "" }
    return ← submitInput agent work cleared prompt followUp
  if binding "tui.input.tab" then
    if let some completion ← complete state.editor state.cwd (commands state) then
      return { state with completion := some completion }
  let editor := state.editor.key (state.columns - 3) state.config.bindings name text
  if editor.text == state.editor.text && editor.cursor == state.editor.cursor then return { state with editor }
  refreshCompletion { state with editor }

private def editorSnapshot (state : State) : Extension.EditorSnapshot :=
  let info := state.info
  let (usage, latest) := state.transcript.editorUsage
  { modelId := info.modelId, modelName := info.modelName, provider := info.provider
    reasoning := info.reasoning, thinking := info.thinking, cwd := state.cwd
    sessionId := info.id, sessionName := info.name, usage
    contextTokens := if state.running && latest.isSome then latest else info.editorContextTokens.or (info.contextTokens.or latest)
    contextWindow := info.contextWindow.getD 0, contextApproximate := info.contextApproximate && !(state.running && latest.isSome)
    autoCompact := info.autoCompact, subscription := info.subscription, running := state.running
    statuses := state.extensionStatuses, columns := state.columns, palette := state.config.palette }

private def editorRows (state : State) (renderers : Array Extension.EditorRenderer) :
    Option Extension.EditorRows :=
  if renderers.isEmpty then none else
    let snapshot := editorSnapshot state
    some (renderers.foldl (init := ({} : Extension.EditorRows)) fun rows render =>
      let more := render snapshot
      { above := rows.above ++ more.above, below := rows.below ++ more.below })

private def render (state : State) (editorRows : Option Extension.EditorRows) : Renderer.Frame :=
  let config := state.config
  let menuLimit := min 9 (state.rows / 3)
  let overlays := if let some overlay := state.overlay then overlay.menu.lines config.palette menuLimit
    else if let some completion := state.completion then completion.menu.lines config.palette menuLimit false
    else #[]
  let status := if state.status.isEmpty && state.running then "Working · Esc to abort" else state.status
  let footer := if editorRows.isNone then
      let (tokens, cost, latest) := state.transcript.used
      let context := if let some window := state.info.contextWindow then
          if window > 0 then s!"{state.info.contextTokens.getD latest * 100 / window}%" else "—"
        else "—"
      let thinking := if state.info.thinking.isEmpty then "" else " · thinking " ++ state.info.thinking
      #[Renderer.plain (state.cwd.toString ++ (if state.info.name.isEmpty then "" else " · " ++ state.info.name)),
        Renderer.plain s!"{state.info.model} · {tokens} tokens · ${cost} · context {context}{thinking}"]
    else #[]
  frame {
    theme := config.palette, columns := state.columns, rows := state.rows, editor := state.editor,
    chat := state.transcript.lines config.palette state.columns state.expanded config.hideThinking,
    scroll := state.scroll, overlays, status := Renderer.plain status, footer, editorRows
  }

private def runScreen (agent : Agent) (initial : State) (work : Work)
    (stdout : IO.FS.Stream) (enableKeyboard : Bool → IO Unit) : IO (UInt32 × State) := do
  let mut state := initial
  let mut input : Input.State := .normal
  let mut previous := none
  let mut previousRows := none
  let mut watched : Option (System.FilePath × IO.FS.SystemTime) := none
  let started ← IO.monoMsNow
  let mut lastSize := started
  let mut kitty := false
  let mut xterm := false
  let mut dirty := true
  while !state.quit && state.login.isNone do
    if ← Terminal.interrupted then return (130, state)
    let now ← IO.monoMsNow
    let force := now - lastSize >= 250
    if force then
      lastSize := now
      let current ← watchedTheme state.config.dir state.config.themes state.config.theme
      let stamp := current.map fun (theme, time) => (theme.path, time)
      if stamp != watched then
        watched := stamp
        if let some (theme, _) := current then
          if let some refreshed ← refreshTheme theme then
            let themes := state.config.themes.map fun item => if item.name == theme.name then refreshed else item
            state := { state with config := { state.config with themes, palette := refreshed.palette } }
            dirty := true
    if let some (columns, rows) ← Input.size force then
      if columns != state.columns || rows != state.rows then
        state := { state with columns, rows }
        dirty := true
    if now - started >= 150 && !kitty && !xterm then
      enableKeyboard false
      xterm := true
    let events ← work.queue.atomically do
      let events ← get
      set (#[] : Array Pending)
      pure events
    let mut refresh := false
    unless events.isEmpty do
      for value in events do
        state := event state value
        if let .event (.agent (.toolExecutionEnd call _)) := value then
          if ["write", "edit"].contains call.name then refresh := true
        if let .finished error := value then
          refresh := true
          state := { state with info := ← (try agent.sessionInfo catch _ => pure state.info) }
          if error.isNone && !(← work.cancelled.atomically get) then
            if let some prompt ← agent.nextPrompt then
              start work (agent.submit prompt)
              state := { state with running := true, status := "" }
          else agent.clearPending
      dirty := true
    let statuses ← (← work.extensionStatuses.get).atomically get
    if statuses != state.extensionStatuses then
      state := { state with extensionStatuses := statuses }
      dirty := true
    if dirty || (force && !state.extensions.isEmpty) then
      let renderers ← state.extensions.filterMapM fun extension =>
        extension.prepareEditor state.cwd refresh
      let rows := editorRows state renderers
      if dirty || rows != previousRows then
        let current := render state rows
        Input.write stdout (Renderer.diff previous current)
        previous := some current
        previousRows := rows
      dirty := false
    let (next, keys) ← Input.read input
    input := next
    for key in keys do
      if key == .kitty then
        unless kitty do
          enableKeyboard true
          kitty := true
      else
        state ← try handleKey agent work stdout state key catch e =>
          pure { state with status := e.toString, overlay := none }
        dirty := true
        if state.quit || state.login.isSome then break
  return (0, state)

def run (agent : Agent) (resume : Bool := false) (prompt : String := "")
    (initialTheme : Option String := none) : IO UInt32 := do
  let info ← agent.sessionInfo
  let cwd ← info.cwd.elim IO.currentDir pure
  let resources ← resourcesFor agent cwd
  let config ← loadConfig resources.paths initialTheme
  for warning in resources.warnings ++ config.warnings do IO.eprintln (Renderer.plain warning)
  let transcript := Transcript.ofMessages (← agent.messages)
  let work : Work := {
    queue := ← Std.Mutex.new #[], cancelled := ← Std.Mutex.new false, task := ← IO.mkRef none
    extensionStatuses := ← IO.mkRef (← Std.Mutex.new #[]) }
  let withWork (action : IO.FS.Stream → (Bool → IO Unit) → IO (UInt32 × State)) :=
    Input.withScreen fun stdout keyboard =>
      try action stdout keyboard
      finally
        work.cancelled.atomically (set true)
        try agent.abort catch _ => pure ()
        if let some task ← work.task.swap none then
          let _ ← IO.wait task
  let mut result ← withWork fun stdout keyboard => do
    let warnings := resources.warnings ++ config.warnings
    let status := (warnings[0]?.getD "").splitOn "\n" |>.head!
    let state ← loadExtensions agent { config, resources, cwd, info, transcript, status }
    let state ← if resume then pure (showMenu { state with editor := state.editor.insert prompt } (.resume true)
        "Resume session" (← agent.sessions))
      else if resources.paths.askToTrust then pure (trustMenu { state with initialPrompt := prompt } .startup)
      else if prompt.isEmpty then pure state else submitInput agent work state prompt
    runScreen agent state work stdout keyboard
  while let some provider := result.2.login do
    let status ← try
      OAuth.login provider
      pure s!"Signed in to {OAuth.displayName provider}"
    catch e => pure e.toString
    result ← withWork (runScreen agent { result.2 with login := none, status } work)
  return result.1

end LeanPi.Interactive
