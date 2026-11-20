import LeanPi.AgentPrint
import LeanPi.Interactive
import LeanPi.InteractiveCompaction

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

private def defaultModelId (provider : String) : String :=
  match provider with
  | "openai-codex" => "gpt-6.1-sol"
  | "anthropic" => Anthropic.defaultModel
  | "openai" => OpenAIChat.defaultModel
  | _ => ""

private def modelRef (value : String) : String × String :=
  match value.splitOn "/" with
  | provider :: id :: rest => (provider, String.intercalate "/" (id :: rest))
  | _ => ("", value)

private def chooseModel (opts : AgentPrint.Args) (settings : Settings.Config)
    (catalog : Array Model) (saved : Option (String × String)) : IO Model := do
  let explicit := (opts.model.map modelRef).filter (! ·.2.isEmpty)
  let provider := opts.provider.or ((explicit.map Prod.fst).filter (! ·.isEmpty))
  let provider := provider.or ((saved.map Prod.fst).or settings.defaultProvider)
  let configured := settings.defaultModel.filter (fun _ => settings.defaultProvider.all (fun name => provider == some name))
  let id := (explicit.map Prod.snd).or (((saved.filter fun (name, _) => provider == some name).map Prod.snd).or configured)
  let find (name id : String) := catalog.find? (fun model => model.provider == name && model.id == id)
  if let some name := provider then
    if name.isEmpty then throw (IO.userError "Specify a non-empty provider")
    if let some id := id then
      if let some model := find name id then return model
      let fallback := fallbackModel name id
      if fallback.transport.isSome then return fallback
      throw (IO.userError s!"Unknown model {name}/{id}")
    if let some model := (find name (defaultModelId name)).or (catalog.find? (·.provider == name)) then return model
    throw (IO.userError s!"Unknown provider {name}")
  if let some id := id then
    let candidates := catalog.filter (fun model => model.id == id || model.name.toLower == id.toLower)
    for model in candidates do
      if ← model.available then return model
    if let some model := candidates[0]? then return model
    return fallbackModel "openai-codex" id
  for name in ["openai-codex", "anthropic", "openai"] do
    if let some model := find name (defaultModelId name) then
      if ← model.available then return model
  for model in catalog do
    if ← model.available then return model
  return (find "openai-codex" (defaultModelId "openai-codex")).getD
    (fallbackModel "openai-codex" (defaultModelId "openai-codex"))

private def selectedThinking (saved : Session.State) : Option String :=
  ((Session.activeEntries saved).reverse.find? (fun e => str e "type" == "thinking_level_change")).map (str · "thinkingLevel")

def loadLive (opts : AgentPrint.Args) (dir cwd : FilePath) (catalog : Array Model)
    (saved : Session.State) (awaitingSelection : Bool := false) : IO LiveSession := do
  let cwd := FilePath.mk ((saved.header.getObjValAs? String "cwd").toOption.getD cwd.toString)
  let settings ← Settings.load dir cwd
  let resources ← Templates.discover dir cwd opts.resourceTrust
  let model ← chooseModel opts settings catalog (Session.selectedModel saved)
  let thinking := model.clamp ((opts.thinking.or ((selectedThinking saved).or settings.defaultThinkingLevel)).getD "medium")
  return { saved, cwd, settings, resources, model, thinking, awaitingSelection }

def remember (live : LiveSession) : IO LiveSession := do
  let mut saved := live.saved
  let model := live.model
  if Session.selectedModel saved != some (model.provider, model.id) then
    saved ← Session.append saved (Json.mkObj [("type", toJson "model_change"),
      ("provider", toJson model.provider), ("modelId", toJson model.id)])
  if selectedThinking saved != some live.thinking then
    saved ← Session.append saved (Json.mkObj [("type", toJson "thinking_level_change"),
      ("thinkingLevel", toJson live.thinking)])
  return { live with saved }

private def sessionsFor (dir cwd : FilePath) : IO (Array Session.State) := do
  let mut result := #[]
  for path in ← Session.recentPaths dir do
    if let some saved ← (try some <$> Session.load path catch _ => pure none) then
      if str saved.header "cwd" == cwd.toString then result := result.push saved
  return result

def resolveSession (dir cwd path : FilePath) : IO Session.State := do
  if path.toString.isEmpty then throw (IO.userError "Specify a session path or ID")
  if ← path.pathExists then return ← Session.load path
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

def providerAgent (opts : AgentPrint.Args) : IO Agent := do
  let dir ← Settings.agentDir
  let cwd ← IO.currentDir
  let catalog ← loadModels dir
  let sessionDir (cwd : FilePath) := opts.sessionDirectory dir cwd
  let persist (cwd : FilePath) := if opts.persist then some (sessionDir cwd) else none
  let newSession (cwd : FilePath) := Session.create cwd (persist cwd)
  let awaitingSelection := opts.resume && opts.session.isNone
  let saved ← if let some path := opts.session then resolveSession (sessionDir cwd) cwd path
    else if awaitingSelection then Session.create cwd
    else if opts.continued then do
      if let some saved ← Session.latest (sessionDir cwd) cwd then pure saved else newSession cwd
    else newSession cwd
  let current ← IO.mkRef (← loadLive opts dir cwd catalog (← opts.nameSession saved) awaitingSelection)
  let trustOverrides ← IO.mkRef ([] : List (FilePath × Bool))
  let trustFor (cwd : FilePath) : IO (Option Bool) := do
    return ((← trustOverrides.get).lookup cwd).or opts.resourceTrust
  let queues ← LeanPi.Agent.Queues.create
  let ensure (live : LiveSession) : IO LiveSession := do
    if !live.awaitingSelection then return live
    let saved ← newSession live.cwd
    let live ← remember { live with saved, awaitingSelection := false }
    current.set live
    return live
  return {
    models := do
      let model := (← current.get).model
      let candidates := if catalog.any (·.fullId == model.fullId) then catalog else catalog.push model
      return (← candidates.filterM Model.available).map Model.fullId
    switchModel := fun id => do
      let model := (catalog.find? (·.fullId == id)).getD (← current.get).model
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
      let parts ← Prompt.sections dir live.cwd live.settings.tools live.resources.skills
      return {
        id := str live.saved.header "id", name := nameOf live.saved, cwd := some live.cwd
        model := live.model.fullId, thinking := live.thinking, contextWindow := some live.model.contextWindow
        contextTokens := some (contextSize live.saved (Prompt.render parts) projected) }
    messages := do
      return (← IO.ofExcept (Session.projected (← current.get).saved true)).map Prod.snd
    resources := some do return (← current.get).resources
    reloadResources := fun decision => do
      let live ← current.get
      if let some decision := decision then
        trustOverrides.modify fun overrides => (live.cwd, decision) :: overrides.filter (·.1 != live.cwd)
      let resources ← Templates.discover dir live.cwd (← trustFor live.cwd)
      current.set { live with resources }
    newSession := do
      let live ← current.get
      current.set (← remember { live with saved := ← newSession live.cwd, awaitingSelection := false })
    nameSession := fun name => do
      let live ← ensure (← current.get)
      let name := ((name.replace "\r" " ").replace "\n" " ").trimAscii.toString
      let saved ← Session.append live.saved (Json.mkObj [("type", toJson "session_info"), ("name", toJson name)])
      current.set { live with saved }
    sessions := do
      let live ← current.get
      let sessions ← sessionsFor (sessionDir live.cwd) live.cwd
      return sessions.filterMap fun saved => saved.path.map fun path =>
        let first := saved.entries.find? (fun e => str (get e "message") "role" == "user")
        let message := first.map (fun e => (fromJson? (α := Message) (get e "message")).toOption) |>.join
        let name := nameOf saved
        let title := if name.isEmpty then (message.map label).getD "Empty session" else name
        { id := path.toString, label := title ++ " · " ++ str saved.header "timestamp" }
    resume := fun path => do
      let saved ← Session.load ⟨path⟩
      let saved := if opts.persist then saved else { saved with path := none }
      let cwd := FilePath.mk ((saved.header.getObjValAs? String "cwd").toOption.getD (← current.get).cwd.toString)
      current.set (← loadLive { resourceTrust := ← trustFor cwd } dir cwd catalog saved)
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
      current.set (← loadLive { resourceTrust := ← trustFor live.cwd } dir live.cwd catalog saved live.awaitingSelection)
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
      let saved ← Session.fork branch live.cwd (persist live.cwd)
      current.set (← remember { live with saved, awaitingSelection := false })
      return message.content.textValue
    enqueue := some fun followUp prompt => if followUp then queues.followUp prompt else queues.steer prompt
    nextPrompt := queues.nextPrompt
    clearPending := queues.clear
    abort := queues.abort
    clipboard := some fun text => do
      let result ← IO.Process.output { cmd := "pbcopy" } (some text)
      unless result.exitCode == 0 do throw (IO.userError "Could not copy to the clipboard")
    compact := some fun focus emit cancelled => do
      let live ← current.get
      let parts ← Prompt.sections dir live.cwd live.settings.tools live.resources.skills
      let changed ← compact current live parts (some focus) emit cancelled
      emit (.status (if changed then "Context compacted" else "Nothing to compact"))
    submit := fun prompt emit cancelled => do
      let live ← ensure (← current.get)
      let live ← remember live
      current.set live
      let history ← IO.ofExcept (Session.messages live.saved)
      let parts ← Prompt.sections dir live.cwd live.settings.tools live.resources.skills
      if let some message ← Prompt.update history parts live.settings.tools then
        current.set { live with saved := ← Session.appendMessage live.saved (.system message) }
      let model := live.model
      let request ← model.request live.thinking (Prompt.render parts) history live.settings.tools
      let some transport := model.transport | throw (IO.userError "Unsupported model API")
      let provider := { transport with streamContext := some model.stream }
      let compactionFailed ← IO.mkRef false
      let result ← LeanPi.Agent.run {
        provider, providerName := model.provider, cwd := live.cwd, request, cancelled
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
