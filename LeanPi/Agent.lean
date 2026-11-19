import LeanPi.Tools
import Std.Sync.Mutex

namespace LeanPi.Agent
open Lean System

inductive QueueMode where
  | oneAtATime | all
  deriving BEq, Inhabited

private structure State where
  running : Bool := false
  cancelled : Bool := false
  steering : Array UserMessage := #[]
  followUp : Array UserMessage := #[]

structure Queues where
  private mk ::
  private state : Std.Mutex State

def Queues.create : IO Queues := do
  return ⟨← Std.Mutex.new {}⟩

def Queues.steer (queues : Queues) (text : String) : IO Unit := do
  let message : UserMessage := { content := .text text, timestamp := ← nowMs }
  queues.state.atomically (modify fun state => { state with steering := state.steering.push message })

def Queues.followUp (queues : Queues) (text : String) : IO Unit := do
  let message : UserMessage := { content := .text text, timestamp := ← nowMs }
  queues.state.atomically (modify fun state => { state with followUp := state.followUp.push message })

def Queues.abort (queues : Queues) : BaseIO Unit :=
  queues.state.atomically (modify fun state => { state with cancelled := true })

private def Queues.drain (queues : Queues) (mode : QueueMode) (steering : Bool) : BaseIO (Array Message) :=
  queues.state.atomically do
    let state ← get
    let pending := if steering then state.steering else state.followUp
    let count := if mode == .all then pending.size else min 1 pending.size
    let rest := pending.extract count pending.size
    set (if steering then { state with steering := rest } else { state with followUp := rest })
    return (pending.extract 0 count).map Message.user

structure Config where
  provider : Provider
  request : ModelRequest
  providerName : String := ""
  cwd : FilePath
  steeringMode : QueueMode := .oneAtATime
  followUpMode : QueueMode := .oneAtATime
  cancelled : BaseIO Bool := pure false

private def reply (config : Config) (request : ModelRequest) (emit : AgentEvent → IO Unit)
    (cancelled : BaseIO Bool) : IO AssistantMessage := do
  let final ← IO.mkRef (none : Option AssistantMessage)
  let onEvent (event : AgentEvent) : IO Unit := do
    match event with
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

private def execute (config : Config) (call : ToolCall) (reason : StopReason)
    (emit : AgentEvent → IO Unit) (cancelled : BaseIO Bool) : IO ToolResultMessage := do
  emit (.toolExecutionStart call)
  let (content, isError) ← try
    if reason == .length then
      throw (IO.userError "Tool call could not be executed because the assistant response was truncated.")
    Tools.checkAbort cancelled
    unless config.request.tools.any (·.name == call.name) && call.«namespace».isNone do
      throw (IO.userError s!"Tool {call.name} not found")
    Tools.run config.cwd call cancelled (fun delta => emit (.toolExecutionUpdate call delta))
  catch error =>
    pure (Tools.text error.toString, true)
  let result : ToolResultMessage := {
    toolCallId := call.id
    toolName := call.name
    content
    isError
    timestamp := ← nowMs }
  emit (.toolExecutionEnd call result)
  return result

/-- Run a prompt with optional conversation history in `request.messages`. -/
def run (config : Config) (queues : Queues) (prompt : String)
    (emit : AgentEvent → IO Unit := fun _ => pure ()) : IO AssistantMessage := do
  let alreadyRunning ← queues.state.atomically do
    let state ← get
    if state.running then return true
    set { state with running := true, cancelled := false }
    return false
  if alreadyRunning then throw (IO.userError "Agent is already running. Use steer or followUp to queue a message.")
  try
    let cancelled : BaseIO Bool := do
      return (← config.cancelled) || (← queues.state.atomically (return (← get).cancelled))
    let mut added := #[]
    let user : Message := .user { content := .text prompt, timestamp := ← nowMs }
    let mut pending := #[user] ++ (← queues.drain config.steeringMode true)
    emit .agentStart
    repeat
      emit .turnStart
      for message in pending do
        emit (.messageEnd message)
        added := added.push message
      let message ← reply config {config.request with messages := config.request.messages ++ added} emit cancelled
      emit (.messageEnd (.assistant message))
      added := added.push (.assistant message)
      let mut results := #[]
      unless [StopReason.error, .aborted, .deferred].contains message.stopReason do
        for block in message.content do
          if let .toolCall call := block then
            let result ← execute config call message.stopReason emit cancelled
            emit (.messageEnd (.toolResult result))
            added := added.push (.toolResult result)
            results := results.push result
      emit (.turnEnd message results)
      if [StopReason.error, .aborted, .deferred].contains message.stopReason then
        emit (.agentEnd added)
        return message
      if ← cancelled then
        let aborted := { message with stopReason := .aborted, errorMessage := some "Request aborted" }
        emit (.error aborted)
        emit (.agentEnd added)
        return aborted
      pending ← queues.drain config.steeringMode true
      if results.isEmpty && pending.isEmpty then
        pending ← queues.drain config.followUpMode false
        if pending.isEmpty then
          emit (.agentEnd added)
          return message
  finally
    queues.state.atomically (modify fun state => { state with running := false })

end LeanPi.Agent
