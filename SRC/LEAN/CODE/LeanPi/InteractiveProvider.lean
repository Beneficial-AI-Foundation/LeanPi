import CODE.LeanPi.AgentPrint
import CODE.LeanPi.Interactive
import CODE.LeanPi.InteractiveCompaction

namespace LeanPi.Interactive
open Lean System Provider.Http Tui

structure LiveSession where
  saved : Session.State
  cwd : FilePath
  settings : Settings.Config
  resources : Templates.Catalog
  model : Model
  thinking : String
  awaitingSelection : Bool := false

def nameOf (session : Session.State) : String :=
  (session.entries.findRev? (fun e => str e "type" == "session_info")).map (str · "name") |>.getD ""

def loadLive (opts : AgentPrint.Args) (dir cwd : FilePath) (catalog : ModelCatalog)
    (saved : Session.State) (awaitingSelection : Bool := false) : IO LiveSession := do
  let settings ← Settings.load dir cwd opts.resourceTrust
  let resources ← Templates.discover dir cwd settings
  let model ← chooseModel opts.provider opts.model settings catalog (Session.selectedModel saved)
  let thinking := model.clamp ((opts.thinking.or ((Session.selectedThinking saved).or settings.defaultThinkingLevel)).getD "medium")
  return { saved, cwd, settings, resources, model, thinking, awaitingSelection }

def remember (live : LiveSession) : IO LiveSession := do
  let mut saved := live.saved
  let model := live.model
  if Session.selectedModel saved != some (model.provider, model.id) then
    saved ← Session.append saved (Json.mkObj [("type", toJson "model_change"),
      ("provider", toJson model.provider), ("modelId", toJson model.id)])
  if Session.selectedThinking saved != some live.thinking then
    saved ← Session.append saved (Json.mkObj [("type", toJson "thinking_level_change"),
      ("thinkingLevel", toJson live.thinking)])
  return { live with saved }

private def sessionsFor (dir cwd : FilePath) : IO (Array Session.State) := do
  let mut result := #[]
  for path in ← Session.pathsForCwd dir cwd do
    if let some saved ← (try some <$> Session.loadForCwd path cwd (some dir) catch _ => pure none) then
      result := result.push saved
  return result

def resolveSession (dir cwd path : FilePath) (overrideDir : Option FilePath) : IO Session.State := do
  if path.toString.isEmpty then throw (IO.userError "Specify a session path or ID")
  if ← path.pathExists then return ← Session.load (← Tools.absolutePath cwd path.toString) overrideDir
  let candidates := (← sessionsFor dir cwd).filter (fun saved => (str saved.header "id").startsWith path.toString)
  let exact := candidates.find? (fun saved => str saved.header "id" == path.toString)
  if let some exact := exact then return exact
  if let #[candidate] := candidates then return candidate
  throw (IO.userError (if candidates.isEmpty then "Session not found" else "Session ID is ambiguous"))

private def label (message : Message) : String :=
  let title := (conversationLine message).replace "\n" " "
  (title.take 160).toString

private def compact (session : IO.Ref LiveSession) (live : LiveSession) (parts : List (String × String))
    (focus : Option String) (emit : Event → IO Unit) (cancelled : BaseIO Bool) : IO Bool := do
  let some (saved, summary) ← compactSession live.saved live.model live.thinking live.settings parts focus cancelled |
    return false
  session.set { live with saved }
  emit (.agent (.messageEnd (.compactionSummary summary)))
  return true

-- Keep admission across session preparation, the agent run and the final queue cleanup.
private def withPrompt (queues : LeanPi.Agent.Queues) (run : IO Unit) : IO Unit := do
  let .started ← queues.apply .start | throw (IO.userError "Agent is already processing.")
  try run finally discard (queues.apply .abandon)

def providerAgent (opts : AgentPrint.Args) (extensions : Array Extension := #[]) : IO Agent := do
  let dir ← Settings.agentDir
  let cwd ← IO.currentDir
  let catalog ← loadModels dir
  let overrideDir ← Settings.sessionDirectory (← Settings.load dir cwd opts.resourceTrust) cwd opts.sessionDir
  let startupSessionDir := overrideDir.getD (Session.directory dir cwd)
  let createSession (cwd : FilePath) := Session.create cwd (if opts.persist then some startupSessionDir else none)
  let awaitingSelection := opts.resume && opts.session.isNone
  let saved ← if let some path := opts.session then resolveSession startupSessionDir cwd path overrideDir
    else if awaitingSelection then Session.create cwd
    else if opts.continued then do
      if let some saved ← Session.latest startupSessionDir cwd then pure saved else createSession cwd
    else createSession cwd
  let sessionDir := if opts.session.isSome then
      (overrideDir.or (saved.path.bind FilePath.parent)).getD startupSessionDir
    else startupSessionDir
  let persist := if opts.persist then some sessionDir else none
  let newSession (cwd : FilePath) := Session.create cwd persist
  let runtimeCwd ← if opts.session.isSome then Tools.absolutePath cwd (str saved.header "cwd") else pure cwd
  let current ← IO.mkRef (← loadLive opts dir runtimeCwd catalog (← opts.nameSession saved) awaitingSelection)
  let startExtensionSession (live : LiveSession) (reason : Extension.SessionStartReason) :=
    Extension.startSession extensions live.cwd live.saved.path reason
  unless awaitingSelection do
    startExtensionSession (← current.get) (if opts.session.isSome || opts.continued then .resume else .startup)
  let trustOverrides ← IO.mkRef ([] : List (FilePath × Bool))
  let trustFor (cwd : FilePath) : IO (Option Bool) := do
    return ((← trustOverrides.get).lookup cwd).or opts.resourceTrust
  let refreshResources (live : LiveSession) (trust : Option Bool) : IO LiveSession := do
    let settings ← Settings.load dir live.cwd trust
    return { live with settings, resources := ← Templates.discover dir live.cwd settings }
  let queues ← LeanPi.Agent.Queues.create
  let ensure (live : LiveSession) : IO LiveSession := do
    if !live.awaitingSelection then return live
    let saved ← newSession live.cwd
    let live ← remember { live with saved, awaitingSelection := false }
    current.set live
    startExtensionSession live .startup
    return live
  return {
    commands := Extension.commandsFor extensions
    extensions
    models := do
      let model := (← current.get).model
      let candidates := if catalog.models.any (·.fullId == model.fullId) then catalog.models else catalog.models.push model
      return (← candidates.filterM Model.available).map fun model =>
        { id := model.fullId, label := if (OAuth.extraIndex model.provider).isSome then
            model.fullId ++ "  " ++ model.name else model.fullId }
    switchModel := fun id => do
      let model := (catalog.models.find? (·.fullId == id)).getD (← current.get).model
      unless model.fullId == id && (← model.available) do throw (IO.userError "Model has no credentials")
      let live ← ensure (← current.get)
      current.set (← remember { live with model, thinking := model.clamp live.thinking })
    thinkingLevels := do return (← current.get).model.levels
    setThinking := fun thinking => do
      let live ← ensure (← current.get)
      current.set (← remember { live with thinking := live.model.clamp thinking })
    sessionInfo := do
      let live ← current.get
      let projected ← IO.ofExcept (Session.projected live.saved)
      let tools := Extension.declarations extensions live.settings.tools
      let parts ← Prompt.sections dir live.cwd tools live.settings.project live.resources.skills
      let powerline := live.resources.paths.compiledPackages.contains Powerline.package
      let subscription ← if powerline && live.model.api == "openai-codex-responses" then do
          let provider := if (← IO.getEnv "LEANPI_TEST_PORT").isSome && (← OAuth.testPort).isNone then
            "leanpi-test" else live.model.provider
          pure (match ← Auth.read provider with | some (.oauth _) => true | _ => false)
        else pure false
      let system := Prompt.render parts
      let contextTokens := contextSize live.saved system projected
      let tail := (Session.activeEntries live.saved).reverse.takeWhile (fun e => str e "type" != "compaction")
      let contextApproximate := powerline && projected.any (fun (_, message) =>
        match message with | .compactionSummary _ => true | _ => false) &&
        !projected.any (fun (entry, message) => match message with
          | .assistant reply => replay reply && reply.usage.contextTokens > 0 && tail.contains entry
          | _ => false)
      return {
        id := str live.saved.header "id", name := nameOf live.saved, cwd := some live.cwd
        model := live.model.fullId, thinking := live.thinking, contextWindow := some live.model.contextWindow
        modelId := live.model.id, modelName := live.model.name, provider := live.model.provider
        reasoning := live.model.reasoning, subscription
        autoCompact := (compactionSettings live.settings live.model).enabled
        contextTokens := some contextTokens
        editorContextTokens := if powerline && projected.isEmpty then some 0 else none
        contextApproximate }
    messages := do
      return (← IO.ofExcept (Session.projected (← current.get).saved true)).map Prod.snd
    resources := some do return (← current.get).resources
    reloadResources := fun decision startupTrust => do
      let live ← current.get
      let trust := decision.or (← trustFor live.cwd)
      let updated ← if startupTrust && live.settings.askToTrust && decision == some true then
        loadLive { opts with resourceTrust := trust } dir live.cwd catalog live.saved live.awaitingSelection
      else refreshResources live trust
      if let some decision := decision then
        trustOverrides.modify fun overrides => (live.cwd, decision) :: overrides.filter (·.1 != live.cwd)
      current.set updated
      unless startupTrust do startExtensionSession updated .reload
    newSession := do
      let live ← current.get
      let live ← refreshResources live (← trustFor live.cwd)
      let updated ← remember { live with saved := ← newSession live.cwd, awaitingSelection := false }
      current.set updated
      startExtensionSession updated .new
    nameSession := fun name => do
      let live ← ensure (← current.get)
      let name := ((name.replace "\r" " ").replace "\n" " ").trimAscii.toString
      let saved ← Session.append live.saved (Json.mkObj [("type", toJson "session_info"), ("name", toJson name)])
      current.set { live with saved }
    sessions := do
      let live ← current.get
      let sessions ← sessionsFor sessionDir live.cwd
      return sessions.filterMap fun saved => saved.path.map fun path =>
        let first := saved.entries.find? (fun e => str (get e "message") "role" == "user")
        let message := first.map (fun e => (fromJson? (α := Message) (get e "message")).toOption) |>.join
        let name := nameOf saved
        let title := if name.isEmpty then (message.map label).getD "Empty session" else name
        { id := path.toString, label := title ++ " · " ++ str saved.header "timestamp" }
    resume := fun path => do
      let cwd := (← current.get).cwd
      let saved ← Session.loadForCwd ⟨path⟩ cwd overrideDir
      let saved := if opts.persist then saved else { saved with path := none }
      let updated ← loadLive { resourceTrust := ← trustFor cwd } dir cwd catalog saved
      current.set updated
      startExtensionSession updated .resume
    tree := do
      let saved := (← current.get).saved
      let mut depths : Std.HashMap String Nat := {}
      let mut choices : Array Choice := #[{ id := "", label := "Session root" }]
      for entry in saved.entries do
        let id := str entry "id"
        let depth := depths[str entry "parentId"]?.getD 0
        depths := depths.insert id (depth + 1)
        let title := match fromJson? (α := Message) (get entry "message") with
          | .ok msg => label msg
          | .error _ => (str entry "type").replace "_" " "
        if !title.isEmpty then
          let indent := String.ofList (List.replicate (min depth 8) ' ')
          let marker := if saved.leaf == some id then "● " else "  "
          choices := choices.push { id, label := indent ++ marker ++ title }
      return choices
    navigate := fun id => do
      let live ← current.get
      let saved ← IO.ofExcept (Session.branch live.saved (if id.isEmpty then none else some id))
      current.set { live with saved }
    forks := do
      let live ← current.get
      return (Session.activeEntries live.saved).reverse.toArray.filterMap fun e =>
        match fromJson? (α := Message) (get e "message") with
        | .ok (.user m) => some { id := str e "id", label := label (.user m) }
        | _ => none
    fork := fun id => do
      let live ← current.get
      let some entry := live.saved.entries.find? (fun e => str e "id" == id) |
        throw (IO.userError "Unknown prompt")
      let .ok (.user message) := fromJson? (α := Message) (get entry "message") |
        throw (IO.userError "Select a user prompt")
      let parent := (entry.getObjValAs? (Option String) "parentId").toOption.join
      let branch ← IO.ofExcept (Session.branch live.saved parent)
      let live ← refreshResources live (← trustFor live.cwd)
      let saved ← Session.fork branch live.cwd persist
      let updated ← remember { live with saved, awaitingSelection := false }
      current.set updated
      startExtensionSession updated .fork
      return message.content.textValue
    enqueue := some fun followUp prompt => if followUp then queues.followUp prompt else queues.steer prompt
    nextPrompt := queues.nextPrompt
    clearPending := queues.clear
    abort := queues.abort
    clipboard := some fun text => do
      let result ← IO.Process.output { cmd := "pbcopy" } (some text)
      unless result.exitCode == 0 do throw (IO.userError "Could not copy to the clipboard")
    compact := some fun focus emit cancelled => do
      let .compactionBegan gen ← queues.apply (.compactBegin true) |
        throw (IO.userError "Agent is already processing.")
      try
        let live ← current.get
        let tools := Extension.declarations extensions live.settings.tools
        let parts ← Prompt.sections dir live.cwd tools live.settings.project live.resources.skills
        let changed ← compact current live parts (some focus) emit cancelled
        emit (.status (if changed then "Context compacted" else "Nothing to compact"))
      finally discard (queues.apply (.compactEnd gen))
    submit := fun prompt emit cancelled => withPrompt queues do
      let live ← ensure (← current.get)
      let live ← remember live
      current.set live
      let history ← IO.ofExcept (Session.messages live.saved)
      let tools := Extension.declarations extensions live.settings.tools
      let parts ← Prompt.sections dir live.cwd tools live.settings.project live.resources.skills
      if let some message ← Prompt.update history parts tools then
        current.set { live with saved := ← Session.appendMessage live.saved (.system message) }
      let model := live.model
      let request ← model.request live.thinking (Prompt.render parts) history tools
      let some transport := model.transport | throw (IO.userError "Unsupported model API")
      let provider := { transport with streamContext := some model.stream }
      let compactionFailed ← IO.mkRef false
      let result ← LeanPi.Agent.run {
        provider, providerName := model.provider, cwd := live.cwd, request, cancelled, extensions
        shellPath := live.settings.shellPath, shellCommandPrefix := live.settings.shellCommandPrefix
        steeringMode := live.settings.steeringMode, followUpMode := live.settings.followUpMode
        expandPrompt := live.resources.expand
        prepareMessages := fun _ => do
          unless (← cancelled) || (← compactionFailed.get) do
            try
              if ← compact current (← current.get) parts none emit cancelled then
                emit (.status "Context compacted")
            catch error =>
              compactionFailed.set true
              emit (.status error.toString)
          IO.ofExcept (Session.messages (← current.get).saved)
      } queues prompt fun event => do
        if let .messageEnd message := event then
          let live ← current.get
          current.set { live with saved := ← Session.appendMessage live.saved message }
        emit (.agent event)
      if [StopReason.aborted, .error, .deferred].contains result.stopReason then
        queues.clear
        throw (IO.userError (result.errorMessage.getD "Agent request failed"))
  }

end LeanPi.Interactive
