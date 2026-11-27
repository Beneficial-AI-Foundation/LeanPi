import LeanPi.Tools
import LeanPi.Extension
import LeanPi.Lifecycle
import Std.Sync.Mutex

namespace LeanPi.Agent
open Lean System

abbrev QueueMode := Lifecycle.QueueMode

/-- The run state shared by the threads of one session (see `LeanPi.Lifecycle`). -/
abbrev Kernel := Lifecycle.LifecycleState UserMessage BashExecutionMessage
abbrev KernelEvent := Lifecycle.Event UserMessage BashExecutionMessage
abbrev KernelEffect := Lifecycle.Effect UserMessage BashExecutionMessage

/-- The lifecycle kernel's state behind a mutex. Every change goes through the kernel's step
function, one event per critical section. -/
structure Queues where
  private mk ::
  private state : Std.Mutex Kernel

def Queues.create : IO Queues := do
  return ⟨← Std.Mutex.new .init⟩

/-- Apply `event`, then run `k` on its effect before releasing the lock, so that effects happen
in the order of their events. `k` must not use `queues`. -/
def Queues.applyWith (queues : Queues) (event : KernelEvent) (k : KernelEffect → IO γ) : IO γ :=
  queues.state.atomically do
    let (next, effect) := Lifecycle.lifecycleStep .real (← get) event
    set next
    k effect

/-- Apply `event` and return its effect. -/
def Queues.apply (queues : Queues) (event : KernelEvent) : BaseIO KernelEffect :=
  queues.state.atomically (modifyGet fun state => (Lifecycle.lifecycleStep .real state event).swap)

/-- The current state, for reading. -/
def Queues.read (queues : Queues) : BaseIO Kernel :=
  queues.state.atomically get

def Queues.enqueue (queues : Queues) (followUp : Bool) (message : UserMessage) : BaseIO Unit :=
  discard (queues.apply (.enqueue followUp message))

def Queues.steer (queues : Queues) (text : String) : IO Unit := do
  queues.enqueue false { content := .text text, timestamp := ← nowMs }

def Queues.followUp (queues : Queues) (text : String) : IO Unit := do
  queues.enqueue true { content := .text text, timestamp := ← nowMs }

private def texts (messages : List UserMessage) : Array String :=
  messages.toArray.map (·.content.textValue)

def Queues.pending (queues : Queues) (clear : Bool := false) : BaseIO (Array String × Array String) := do
  if clear then
    match ← queues.apply .clear with
    | .cleared steering followUp => return (texts steering, texts followUp)
    | _ => return (#[], #[])
  let state ← queues.read
  return (texts state.steering, texts state.followUp)

def Queues.abort (queues : Queues) : BaseIO Unit :=
  discard (queues.apply .abort)

def Queues.drain (queues : Queues) (mode : QueueMode) (steering : Bool) : BaseIO (Array Message) := do
  match ← queues.apply (.drain mode steering) with
  | .delivered messages => return messages.toArray.map Message.user
  | _ => return #[]

def Queues.nextPrompt (queues : Queues) : BaseIO (Option String) := do
  let steering ← queues.drain .oneAtATime true
  let pending ← if steering.isEmpty then queues.drain .oneAtATime false else pure steering
  return pending[0]?.bind fun | .user message => some message.content.textValue | _ => none

def Queues.clear (queues : Queues) : BaseIO Unit :=
  discard (queues.pending true)

structure Config where
  provider : Provider
  request : ModelRequest
  providerName : String := ""
  cwd : FilePath
  extensions : Array Extension := #[]
  shellPath : Option String := none
  shellCommandPrefix : Option String := none
  steeringMode : QueueMode := .oneAtATime
  followUpMode : QueueMode := .oneAtATime
  cancelled : BaseIO Bool := pure false
  expandPrompt : String → IO String := pure
  prepareMessages : Array Message → IO (Array Message) := pure
  queueModes : BaseIO (Option (QueueMode × QueueMode)) := pure none
  onDequeue : IO Unit := pure ()
  /-- Deliver queued steering messages before the first turn. False when the initial messages
  already are the steering messages for that turn. -/
  drainSteeringFirst : Bool := true

private def toolCalls (message : AssistantMessage) : Array ToolCall :=
  message.content.filterMap fun
    | .toolCall call => some call
    | _ => none

private def closePending (messages : Array Message) : IO (Array Message) := do
  let mut history := #[]
  let mut pending := #[]
  let mut held := #[]
  for message in messages do
    match message with
    | .toolResult result =>
      if pending.any (·.id == result.toolCallId) then
        pending := pending.filter (·.id != result.toolCallId)
        history := history.push message
      continue
    | .system _ =>
      if !pending.isEmpty then
        held := held.push message
        continue
    | _ => pure ()
    for call in pending do
      history := history.push (.toolResult {
        toolCallId := call.id
        toolName := call.name
        content := Tools.text "No result provided"
        timestamp := ← nowMs
        isError := true })
    pending := #[]
    history := history ++ held
    held := #[]
    if let .assistant msg := message then
      if [StopReason.error, .aborted, .deferred].contains msg.stopReason then continue
      pending := toolCalls msg
    history := history.push message
  return history ++ held

private def reply (config : Config) (request : ModelRequest) (emit : AgentEvent → IO Unit)
    (cancelled : BaseIO Bool) : IO AssistantMessage := do
  let final ← IO.mkRef (none : Option AssistantMessage)
  let onEvent (event : AgentEvent) : IO Unit := do
    match event with
    | .start message => emit (.messageStart (.assistant message))
    | .done message | .error message => final.set (some message)
    | _ => pure ()
    emit event
  if !(← cancelled) then
    if let some stream := config.provider.streamContext then
      stream request onEvent cancelled
    else
      throw (IO.userError "Provider does not support conversation context")
  if let some message ← final.get then return message
  let aborted ← cancelled
  let message : AssistantMessage := {
    api := ""
    provider := config.providerName
    model := request.model
    timestamp := ← nowMs
    stopReason := if aborted then .aborted else .error
    errorMessage := some (if aborted then "Request aborted" else "Provider stream ended without a final response") }
  emit (.error message)
  return message

private def rejectionText (call : ToolCall) : Guard.Rejection → String
  | .truncated => s!"Tool call \"{call.name}\" was not executed: the response hit the output token limit, so its arguments may be truncated. Re-issue the tool call with complete arguments."
  | .aborted => "Operation aborted"
  | .unknownTool => s!"Tool {call.name} not found"
  | .blocked reason => reason

private def execute (config : Config) (call : ToolCall) (reason : StopReason)
    (emit : AgentEvent → IO Unit) (cancelled : BaseIO Bool) : IO ToolResultMessage := do
  emit (.toolExecutionStart call)
  let started ← IO.mkRef (none : Option Nat)
  let blocked ← IO.mkRef false
  let (content, isError) ← try
    let known := config.request.tools.any (·.name == call.name) && call.«namespace».isNone
    let guards := (config.extensions.map fun e => (e.name, e.toolCall)).toList
    match ← Guard.authorizeCall call (reason == .length) known cancelled guards with
    | .error rejection =>
      -- Like Pi, a guard that fails blocks the call instead of allowing it.
      if let .blocked _ := rejection then blocked.set true
      throw (IO.userError (rejectionText call rejection))
    | .ok permit =>
      started.set (some (← IO.monoMsNow))
      let update := fun delta => emit (.toolExecutionUpdate call delta)
      let tool := config.extensions.reverse.findSome? fun ext =>
        ext.tools.findRev? (·.declaration.name == call.name)
      let run := tool.map Extension.Tool.invoke |>.getD fun cwd call permit cancelled update shell
        commandPrefix => Tools.run cwd call permit cancelled update shell commandPrefix
      run config.cwd call permit cancelled update config.shellPath config.shellCommandPrefix
  catch error =>
    pure (Tools.text error.toString, true)
  let durationMs ← (← started.get).mapM fun start => return ((← IO.monoMsNow) - start).toFloat
  let result : ToolResultMessage := {
    toolCallId := call.id
    toolName := call.name
    content
    isError
    durationMs
    timestamp := ← nowMs }
  -- Like Pi, a blocked call returns the guard's reason without running tool_result hooks.
  let result ← if ← blocked.get then pure result else Extension.afterToolCall config.extensions call result
  emit (.toolExecutionEnd call result)
  return result

def runMessages (config : Config) (queues : Queues) (initial : Array Message)
    (emit : AgentEvent → IO Unit := fun _ => pure ()) : IO AssistantMessage := do
  let config := { config with request.tools := Extension.declarations config.extensions config.request.tools }
  let finish (messages : Array Message) : IO Unit := do
    Extension.endAgent config.extensions messages
    emit (.agentEnd messages)
  let alreadyRunning ← match ← queues.apply .runBegin with
    | .alreadyRunning => pure true
    | _ => pure false
  if alreadyRunning then throw (IO.userError "Agent is already running. Use steer or followUp to queue a message.")
  try
    let cancelled : BaseIO Bool := do
      return (← config.cancelled) || (← queues.read).cancelled
    let mut added := #[]
    let drain (steering : Bool) : IO (Array Message) := do
      let (steeringMode, followUpMode) := (← config.queueModes).getD (config.steeringMode, config.followUpMode)
      let pending ← queues.drain (if steering then steeringMode else followUpMode) steering
      unless pending.isEmpty do config.onDequeue
      return pending
    let mut pending := initial
    emit .agentStart
    if config.drainSteeringFirst then pending := pending ++ (← drain true)
    repeat
      emit .turnStart
      for message in pending do
        let message ← match message with
          | .user { content := .text text, timestamp } =>
            pure (.user { content := .text (← config.expandPrompt (← Extension.rewrite config.extensions text)), timestamp })
          | _ => pure message
        emit (.messageStart message)
        emit (.messageEnd message)
        added := added.push message
      let messages ← closePending (← config.prepareMessages (config.request.messages ++ added))
      let message ← reply config { config.request with messages } emit cancelled
      emit (.messageEnd (.assistant message))
      added := added.push (.assistant message)
      let mut results := #[]
      unless [StopReason.error, .aborted, .deferred].contains message.stopReason do
        for call in toolCalls message do
          let result ← execute config call message.stopReason emit cancelled
          emit (.messageStart (.toolResult result))
          emit (.messageEnd (.toolResult result))
          added := added.push (.toolResult result)
          results := results.push result
      emit (.turnEnd message results)
      if [StopReason.error, .aborted, .deferred].contains message.stopReason then
        finish added
        return message
      if ← cancelled then
        let aborted := { message with stopReason := .aborted, errorMessage := some "Request aborted" }
        emit (.error aborted)
        finish added
        return aborted
      pending ← drain true
      if results.isEmpty && pending.isEmpty then
        pending ← drain false
        if pending.isEmpty then
          finish added
          return message
  finally
    discard (queues.apply .runEnd)

/-- Run a prompt with optional conversation history in `request.messages`. -/
def run (config : Config) (queues : Queues) (prompt : String)
    (emit : AgentEvent → IO Unit := fun _ => pure ()) : IO AssistantMessage := do
  runMessages config queues #[.user { content := .text prompt, timestamp := ← nowMs }] emit

end LeanPi.Agent
