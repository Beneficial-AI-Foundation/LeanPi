import CODE.LeanPi.InteractiveProvider
import CODE.LeanPi.JsonModeEvents

namespace LeanPi.Rpc
open Lean System Interactive Provider.Http

structure Runtime where
  dir : FilePath
  opts : AgentPrint.Args
  extensions : Array Extension
  catalog : ModelCatalog
  live : Std.Mutex LiveSession
  sessionDir : IO.Ref FilePath
  queues : LeanPi.Agent.Queues
  emit : Json → IO Unit
  lifecycle : Std.Mutex Unit
  cancelled : IO.Ref Bool
  retrying : IO.Ref Bool
  retryAborted : IO.Ref Bool
  autoCompact : IO.Ref (Option Bool)
  autoRetry : IO.Ref (Option Bool)
  modes : IO.Ref (LeanPi.Agent.QueueMode × LeanPi.Agent.QueueMode)

def Runtime.openSession (opts : AgentPrint.Args) (emit : Json → IO Unit)
    (extensions : Array Extension := #[]) : IO Runtime := do
  let dir ← Settings.agentDir
  let cwd ← IO.currentDir
  let catalog ← loadModels dir
  let overrideDir ← Settings.sessionDirectory (← Settings.load dir cwd opts.resourceTrust) cwd opts.sessionDir
  let sessionDir := overrideDir.getD (Session.directory dir cwd)
  let saved ← if let some path := opts.session then resolveSession sessionDir cwd path overrideDir
    else if opts.continued || opts.resume then do
      if let some saved ← Session.latest sessionDir cwd then pure saved
      else Session.create cwd (if opts.persist then some sessionDir else none)
    else Session.create cwd (if opts.persist then some sessionDir else none)
  let sessionDir := (overrideDir.or (saved.path.bind FilePath.parent)).getD sessionDir
  let cwd ← if opts.session.isSome then Tools.absolutePath cwd (str saved.header "cwd") else pure cwd
  let live ← remember (← loadLive opts dir cwd catalog (← opts.nameSession saved))
  let reason := if opts.continued || opts.resume || opts.session.isSome then
    Extension.SessionStartReason.resume else .startup
  Extension.startSession extensions cwd live.saved.path reason
  return {
    dir, opts, catalog, extensions, live := ← Std.Mutex.new live, sessionDir := ← IO.mkRef sessionDir
    queues := ← LeanPi.Agent.Queues.create, emit
    lifecycle := ← Std.Mutex.new (), cancelled := ← IO.mkRef false
    retrying := ← IO.mkRef false, retryAborted := ← IO.mkRef false
    autoCompact := ← IO.mkRef none, autoRetry := ← IO.mkRef none
    modes := ← IO.mkRef (live.settings.steeringMode, live.settings.followUpMode) }

def Runtime.command (rt : Runtime) (text : String) : Option (Extension.Command × String) :=
  Extension.findCommand (Extension.commandsFor rt.extensions) text

def Runtime.showExtensionMessage (rt : Runtime) (message : String) : IO Unit := do
  rt.emit (typed "extension_ui_request" [("id", toJson (← Session.uuid)), ("method", toJson "notify"),
    ("message", toJson message), ("notifyType", toJson "info")])

def Runtime.snapshot (rt : Runtime) : BaseIO LiveSession := rt.live.atomically get

def Runtime.appendEntry (rt : Runtime) (entry : Json) : IO Session.State :=
  rt.live.atomically do
    let live ← get
    let saved ← Session.append live.saved entry
    set { live with saved }
    return saved

private def Runtime.appendBash (rt : Runtime) (message : BashExecutionMessage) : IO Unit :=
  discard (rt.appendEntry (typed "message" [("message", JsonMode.messageJson (.bashExecution message))]))

/-- Write bash records that the kernel released, in order. On a failure, hold the unwritten ones
again and rethrow. -/
private def Runtime.appendHeld (rt : Runtime) (held : List BashExecutionMessage) : IO Unit := do
  for (message, i) in held.zipIdx do
    try rt.appendBash message catch error =>
      discard (rt.queues.apply (.restore (held.drop i)))
      throw error

def Runtime.recordBash (rt : Runtime) (message : BashExecutionMessage) : IO Unit :=
  rt.lifecycle.atomically do
    if let .flush held next ← rt.queues.apply (.record message) then
      rt.appendHeld held
      if let some message := next then rt.appendBash message

def Runtime.flushPendingBash (rt : Runtime) : IO Unit :=
  rt.lifecycle.atomically do
    if let .flush held _ ← rt.queues.apply .flushHeld then rt.appendHeld held

def logPromptError (error : IO.Error) : BaseIO Unit := do
  discard <| (do (← IO.getStderr).putStrLn error.toString : IO Unit).toBaseIO

/-- Settle a prompt whose task threw, under the lifecycle mutex: write the held bash records if
the kernel releases them (they stay held if that fails), then emit the settlement in the same
step that clears `busy`. -/
def Runtime.failRun (rt : Runtime) : IO Unit :=
  rt.lifecycle.atomically do
    let mut writeHeld := true
    repeat
      let aborted ← rt.cancelled.get
      let effect ← rt.queues.applyWith (.fail aborted writeHeld) fun effect => do
        if let .settled aborted := effect then rt.emit (JsonMode.settled aborted)
        return effect
      let .flush held _ := effect | break
      try rt.appendHeld held catch error =>
        logPromptError error
        writeHeld := false

def Runtime.models (rt : Runtime) : IO (Array Model) := do
  let model := (← rt.snapshot).model
  let catalog := if rt.catalog.models.any (·.fullId == model.fullId) then rt.catalog.models else rt.catalog.models.push model
  catalog.filterM Model.available

def Runtime.settings (rt : Runtime) (live : LiveSession) : IO Settings.Config := do
  if let some enabled ← rt.autoCompact.get then
    let config : Json := Json.mkObj [("enabled", toJson enabled)]
    return { live.settings with compaction := live.settings.compaction.push config }
  return live.settings

def Runtime.compactionEnabled (rt : Runtime) (live : LiveSession) : IO Bool := do
  return (← rt.autoCompact.get).getD (compactionSettings live.settings live.model).enabled

def queueFields (queues : Array String × Array String) : List (String × Json) :=
  [("steering", toJson queues.1), ("followUp", toJson queues.2)]

def Runtime.queueUpdate (rt : Runtime) : IO Unit :=
  rt.queues.withPending fun pending => rt.emit (typed "queue_update" (queueFields pending))

def Runtime.reset (rt : Runtime) (live : LiveSession) (sessionDir : FilePath)
    (reason : Extension.SessionStartReason) : IO Unit := do
  rt.live.atomically (set live)
  rt.sessionDir.set sessionDir
  rt.queues.clear
  rt.modes.set (live.settings.steeringMode, live.settings.followUpMode)
  Extension.startSession rt.extensions live.cwd live.saved.path reason

def Runtime.abort (rt : Runtime) : BaseIO Unit := do
  rt.lifecycle.atomically do
    rt.queues.abort
    rt.cancelled.set true
  rt.retryAborted.set true

def Runtime.interrupted (rt : Runtime) : BaseIO Bool := do
  return (← rt.cancelled.get) || (← Terminal.interrupted)

structure RetrySettings where
  enabled : Bool := true
  maxRetries : Nat := 3
  baseDelayMs : Nat := 2000
  maxDelayMs : Nat := 60000

private def RetrySettings.delay (settings : RetrySettings) (attempt : Nat) : Nat :=
  min settings.maxDelayMs (settings.baseDelayMs * 2 ^ min (attempt - 1) 32)

def Runtime.retrySettings (rt : Runtime) (settings : Settings.Config) : IO RetrySettings := do
  -- Project settings exist only for a trusted project.
  let layers := #[get settings.global "retry", get (Settings.projectSettings settings.project) "retry"]
  let config := layers.foldl (init := ({} : RetrySettings)) fun old layer => {
    enabled := (layer.getObjValAs? Bool "enabled").toOption.getD old.enabled
    maxRetries := (layer.getObjValAs? Nat "maxRetries").toOption.getD old.maxRetries
    baseDelayMs := (layer.getObjValAs? Nat "baseDelayMs").toOption.getD old.baseDelayMs
    maxDelayMs := (layer.getObjValAs? Nat "maxAgentDelayMs").toOption.getD old.maxDelayMs }
  return { config with enabled := (← rt.autoRetry.get).getD config.enabled }

private def overflowError (text : String) : Bool :=
  #["context_length_exceeded", "context window", "context length", "prompt is too long"].any
    fun fragment => (text.toLower.splitOn fragment).length > 1

private def overflow (message : AssistantMessage) : Bool :=
  message.stopReason == .error && message.errorMessage.any overflowError

private def retryableError (text : String) : Bool :=
  let text := text.toLower
  !overflowError text &&
    (#["429", "500", "502", "503", "504", "529", "overload", "rate limit", "transfer failed",
       "ended before a terminal response"].any fun fragment => (text.splitOn fragment).length > 1)

private def retryable (message : AssistantMessage) : Bool :=
  message.stopReason == .error && message.errorMessage.any retryableError

private def waitRetry (rt : Runtime) (delay : Nat) (scheduled : IO Unit) : IO Bool := do
  let deadline := (← IO.monoMsNow) + delay
  rt.retryAborted.set false
  rt.retrying.set true
  try
    scheduled
    repeat
      if (← rt.retryAborted.get) || (← rt.interrupted) then return false
      let left := deadline - (← IO.monoMsNow)
      if left == 0 then return true
      IO.sleep (min left 25).toUInt32
  finally
    rt.retrying.set false

private def Runtime.summarize (rt : Runtime) (settings : Settings.Config) (reason : String)
    (action : IO α) : IO α := do
  let retry ← rt.retrySettings settings
  let mut attempt := 0
  let retried ← IO.mkRef false
  try
    repeat
      let result ← try Except.ok <$> action catch error => pure (Except.error error)
      match result with
      | .ok value => return value
      | .error error =>
        unless retry.enabled && attempt < retry.maxRetries && retryableError error.toString && !(← rt.interrupted) do
          throw error
        attempt := attempt + 1
        retried.set true
        let delay := retry.delay attempt
        let resume ← waitRetry rt delay do
          rt.emit (typed "summarization_retry_scheduled" [("attempt", toJson attempt),
            ("maxAttempts", toJson retry.maxRetries), ("delayMs", toJson delay), ("errorMessage", toJson error.toString)])
        unless resume do throw error
        rt.emit (typed "summarization_retry_attempt_start" [("source", toJson "compaction"), ("reason", toJson reason)])
  finally
    if ← retried.get then rt.emit (typed "summarization_retry_finished" [])

def Runtime.compact (rt : Runtime) (reason : String) (focus : Option String)
    (willRetry : Bool := false) : IO (Option Json) := do
  let live ← rt.snapshot
  let settings ← rt.settings live
  let parts ← Prompt.sections rt.dir live.cwd settings.tools settings.project live.resources.skills
  let before ← IO.ofExcept (Session.projected live.saved)
  let config := compactionSettings settings live.model
  if reason == "threshold" then
    unless (← rt.compactionEnabled live) &&
        contextSize live.saved (Prompt.render parts) before > live.model.contextWindow - config.reserveTokens do
      return none
  let gen ← match ← rt.queues.apply (.compactBegin false) with
    | .compactionBegan gen => pure gen
    | _ => pure 0
  try
    rt.emit (typed "compaction_start" [("reason", toJson reason)])
    let result ← try
      if reason == "manual" && live.saved.entries.back?.any (fun entry => str entry "type" == "compaction") then
        throw (IO.userError "Already compacted")
      let focus := if reason == "overflow" then some "" else focus
      let some (saved, summary) ← rt.summarize settings reason
          (compactSession live.saved live.model live.thinking settings parts focus rt.interrupted (some rt.appendEntry)) |
        throw (IO.userError "Nothing to compact (session too small)")
      let entry := saved.entries.back!
      let after ← IO.ofExcept (Session.projected saved)
      let estimated := contextSize saved (Prompt.render parts) after
      pure (Json.mkObj ([("summary", toJson summary.summary), ("firstKeptEntryId", get entry "firstKeptEntryId"),
        ("tokensBefore", toJson summary.tokensBefore), ("estimatedTokensAfter", toJson estimated),
        ("details", get entry "details")] ++ summary.usage.toList.map ("usage", JsonMode.usageJson ·)))
    catch error =>
      let aborted ← rt.interrupted
      discard (rt.queues.apply (.compactEnd gen))
      let fields := [("reason", toJson reason), ("aborted", toJson aborted), ("willRetry", toJson false)]
      rt.emit (typed "compaction_end" (fields ++ if aborted then [] else
        [("errorMessage", toJson ("Compaction failed: " ++ error.toString))]))
      if reason == "manual" then throw error else return none
    discard (rt.queues.apply (.compactEnd gen))
    rt.emit (typed "compaction_end" [("reason", toJson reason), ("result", result),
      ("aborted", toJson false), ("willRetry", toJson willRetry)])
    return some result
  finally
    discard (rt.queues.apply (.compactEnd gen))

def Runtime.userMessage (rt : Runtime) (prompt : String) (images : Array ImageContent) : IO UserMessage := do
  let prompt ← (← rt.snapshot).resources.expand (← Extension.rewrite rt.extensions prompt)
  let content := .blocks (#[.text { text := prompt }] ++ images.map ContentBlock.image)
  return { content, timestamp := ← nowMs }

def Runtime.preflight (rt : Runtime) : IO Unit := do
  let live ← rt.snapshot
  unless ← live.model.available do
    throw (IO.userError s!"No API key found for \"{live.model.provider}\".")

/-- Defer a steering dequeue notification until agent start. If preparation throws first,
attempt the pending notification and propagate the preparation error. -/
def withDeferredQueueUpdate (update : IO Unit) (run : BaseIO Unit → IO Unit → IO Unit) : IO Unit := do
  let pending ← IO.mkRef false
  let flush : IO Unit := do
    if ← pending.swap false then update
  try run (pending.set true) flush catch error =>
    discard flush.toBaseIO
    throw error
  flush

private def Runtime.submitLoop (rt : Runtime) (user : UserMessage)
    (deferUpdate : BaseIO Unit) (flushUpdate : IO Unit) : IO Unit := do
  let mut initial := #[Message.user user]
  -- Steering messages that the end of the previous run took for the next turn.
  let mut steered := #[]
  let mut attempt := 0
  let mut overflowHandled := false
  let mut wasAborted := false
  let mut retryError : Option String := none
  repeat
    let live ← rt.snapshot
    let tools := Extension.declarations rt.extensions live.settings.tools
    let parts ← Prompt.sections rt.dir live.cwd tools live.settings.project live.resources.skills
    let history ← IO.ofExcept (Session.messages live.saved)
    let update ← if initial.isEmpty then pure none else Prompt.update history parts tools
    let prompts := (update.toArray.map Message.system) ++ initial ++ steered
    let model := live.model
    let request ← model.request live.thinking (Prompt.render parts) history tools
    let some transport := model.transport | throw (IO.userError "Unsupported model API")
    let retry ← rt.retrySettings live.settings
    let stream (request : ModelRequest) (emit : Emit) (cancelled : BaseIO Bool) :=
      model.stream request (fun event => emit (match event with
        | .done message => .done { message with thinkingLevel := some live.thinking }
        | .error message => .error { message with thinkingLevel := some live.thinking }
        | other => other)) cancelled
    let provider := { transport with streamContext := some stream }
    let last ← IO.mkRef (none : Option AssistantMessage)
    let lastId ← IO.mkRef (none : Option String)
    let willRetry : BaseIO Bool := do
      let some reply ← last.get | return false
      return !(← rt.interrupted) && ((retry.enabled && attempt < retry.maxRetries && retryable reply) ||
        (!overflowHandled && (← rt.autoCompact.get).getD (compactionSettings live.settings model).enabled && overflow reply))
    let emit ← JsonMode.events rt.emit willRetry
    let result ← LeanPi.Agent.runMessages {
      provider, providerName := model.provider, request, cwd := live.cwd, cancelled := rt.interrupted, extensions := rt.extensions
      shellPath := live.settings.shellPath, shellCommandPrefix := live.settings.shellCommandPrefix
      queueModes := some <$> rt.modes.get, onDequeue := rt.queueUpdate
      drainSteeringFirst := steered.isEmpty
      prepareMessages := fun _ => do
        unless ← rt.interrupted do discard (rt.compact "threshold" none)
        IO.ofExcept (Session.messages (← rt.snapshot).saved)
    } rt.queues prompts fun event => do
      if let .messageEnd message := event then
        let saved ← rt.appendEntry (typed "message" [("message", JsonMode.messageJson message)])
        if let .assistant reply := message then
          last.set (some reply)
          lastId.set saved.leaf
      emit event
      if let .agentStart := event then flushUpdate
    initial := #[]
    steered := #[]
    wasAborted := wasAborted || result.stopReason == .aborted || (← rt.interrupted)
    retryError := result.errorMessage
    if !wasAborted && !overflowHandled && overflow result && (← rt.compactionEnabled live) then
      overflowHandled := true
      if (← rt.compact "overflow" none true).isSome then continue
    if !wasAborted && retry.enabled && attempt < retry.maxRetries && retryable result then
      attempt := attempt + 1
      let delay := retry.delay attempt
      let resumed ← waitRetry rt delay do
        rt.emit (typed "auto_retry_start" [("attempt", toJson attempt), ("maxAttempts", toJson retry.maxRetries),
          ("delayMs", toJson delay), ("errorMessage", toJson (result.errorMessage.getD "Unknown error"))])
        if let some target ← lastId.get then
          discard (rt.appendEntry (typed "context_edit" [("targetId", toJson target), ("replacement", Json.null)]))
      if resumed then continue
      retryError := some "Retry cancelled"
    let (shouldContinue, followUp, steering) ← rt.lifecycle.atomically do
      -- The first `settle` releases the held bash records; once they are written, the next one
      -- continues with queued messages or settles.
      repeat
        let interrupted ← Terminal.interrupted
        let aborted := wasAborted || (← rt.interrupted)
        let (steeringMode, followUpMode) ← rt.modes.get
        let effect ← rt.queues.applyWith (.settle interrupted aborted steeringMode followUpMode) fun effect => do
          if let .settled aborted := effect then
            if attempt > 0 then
              let fields := [("attempt", toJson attempt), ("success", toJson retryError.isNone)]
              rt.emit (typed "auto_retry_end" (fields ++ retryError.toList.map ("finalError", toJson ·)))
            rt.emit (JsonMode.settled aborted)
          return effect
        match effect with
        | .flush held _ => rt.appendHeld held
        | .continue taken drainFollowUp steering =>
          rt.cancelled.set false
          let messages := taken.toArray.map Message.user
          let messages ← if drainFollowUp then rt.queues.drain (← rt.modes.get).2 false else pure messages
          unless messages.isEmpty do
            if steering then deferUpdate else rt.queueUpdate
          return (true, messages, steering)
        | _ => return (false, #[], false)
      return (false, #[], false)
    if shouldContinue then
      if steering then steered := followUp else initial := followUp
      continue
    break

def Runtime.submit (rt : Runtime) (user : UserMessage) : IO Unit :=
  withDeferredQueueUpdate rt.queueUpdate (rt.submitLoop user)

end LeanPi.Rpc
