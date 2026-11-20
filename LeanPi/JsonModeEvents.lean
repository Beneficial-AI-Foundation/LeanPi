import LeanPi.Tools.Definitions
import LeanPi.Providers.HttpStream
import Std.Sync.Mutex

namespace LeanPi.JsonMode
open Lean Provider.Http

def output : IO (Json → IO Unit) := do
  let stdout ← IO.getStdout
  let lock ← Std.Mutex.new ()
  return fun json => do
    let line := json.compress
    lock.atomically do
      stdout.putStrLn line
      stdout.flush

def omitNullFields (value : Json) : Json :=
  match value.getObj? with
  | .ok fields => Json.mkObj (fields.toList.filter (! ·.2.isNull))
  | .error _ => value

private def blockJson (block : ContentBlock) : Json :=
  omitNullFields (toJson block)

def floatJson (value : Float) : Json :=
  if value == 0 || !value.isFinite then toJson value else
    -- The default Float JSON encoder rounds to six decimal places.
    let (fraction, shift) := value.abs.frExp
    let mantissa := Int.ofNat ((fraction * 9007199254740992).toUInt64.toNat)
    let mantissa := if value < 0 then -mantissa else mantissa
    let shift := shift - 53
    if shift >= 0 then toJson (mantissa * 2 ^ shift.toNat)
    else
      let exponent := (-shift).toNat
      .num ⟨mantissa * 5 ^ exponent, exponent⟩

def usageJson (usage : Usage) : Json :=
  let cost := usage.cost
  let value := Json.mkObj ([("input", floatJson cost.input), ("output", floatJson cost.output),
    ("cacheRead", floatJson cost.cacheRead), ("cacheWrite", floatJson cost.cacheWrite), ("total", floatJson cost.total)] ++
    cost.totalFromProvider.toList.map ("totalFromProvider", toJson ·))
  (omitNullFields (toJson usage)).setObjVal! "cost" value

def messageJson (message : Message) : Json :=
  let base := omitNullFields (toJson message)
  let blocks := fun (content : Array ContentBlock) => toJson (content.map blockJson)
  let content := fun (value : TextOrBlocks) => match value with
    | .text text => toJson text
    | .blocks values => blocks values
  let withUsage := fun (json : Json) (usage : Option Usage) =>
    usage.elim json (fun usage => json.setObjVal! "usage" (usageJson usage))
  match message with
  | .assistant m => withUsage (base.setObjVal! "content" (blocks m.content)) (some m.usage)
  | .toolResult m => withUsage (base.setObjVal! "content" (blocks m.content)) m.usage
  | .compactionSummary m => withUsage base m.usage
  | .user m => base.setObjVal! "content" (content m.content)
  | .custom m => base.setObjVal! "content" (content m.content)
  | .branchSummary _ | .other _ => toJson message
  | _ => base

def messageEvent (kind : String) (message : Message) : Json :=
  typed kind [("message", messageJson message)]

def agentEnd (messages : Array Message) (willRetry : Bool) : Json :=
  typed "agent_end" [("messages", toJson (messages.map messageJson)), ("willRetry", toJson willRetry)]

def settled (aborted : Bool) : Json :=
  typed "agent_settled" [("aborted", toJson aborted)]

private def update (kind : String) (index : Nat) (message : AssistantMessage)
    (fields : List (String × Json) := []) : Json :=
  typed "message_update" [("usage", usageJson message.usage),
    ("assistantMessageEvent", typed kind (("contentIndex", toJson index) :: fields))]

private def toolFields (call : ToolCall) : List (String × Json) :=
  [("toolCallId", toJson call.id), ("toolName", toJson call.name)]

def events (emit : Json → IO Unit) (willRetry : BaseIO Bool := pure false) :
    IO (AgentEvent → IO Unit) := do
  let running ← IO.mkRef ({} : Std.HashMap String Nat)
  let partials ← IO.mkRef ({} : Std.HashMap String String)
  let started ← IO.mkRef false
  return fun event => do
    match event with
    | .agentStart => emit (typed "agent_start" [])
    | .agentEnd messages => emit (agentEnd messages (← willRetry))
    | .turnStart =>
      started.set false
      emit (typed "turn_start" [])
    | .turnEnd message results => emit (typed "turn_end" [
      ("message", messageJson (.assistant message)), ("toolResults", toJson (results.map (messageJson ∘ Message.toolResult)))])
    | .messageStart message =>
      if let .assistant _ := message then started.set true
      emit (messageEvent "message_start" message)
    | .messageEnd message =>
      if let .assistant value := message then
        unless ← started.get do emit (messageEvent "message_start" (.assistant value))
      emit (messageEvent "message_end" message)
    | .textStart i message => emit (update "text_start" i message)
    | .textDelta i delta message => emit (update "text_delta" i message [("delta", toJson delta)])
    | .textEnd i content message => emit (update "text_end" i message [("content", toJson content)])
    | .thinkingStart i message => emit (update "thinking_start" i message)
    | .thinkingDelta i delta message => emit (update "thinking_delta" i message [("delta", toJson delta)])
    | .thinkingEnd i content message => emit (update "thinking_end" i message [("content", toJson content)])
    | .toolCallStart i message =>
      if let some (.toolCall call) := message.content[i]? then
        emit (update "toolcall_start" i message [("id", toJson call.id), ("toolName", toJson call.name)])
    | .toolCallDelta i delta message => emit (update "toolcall_delta" i message [("delta", toJson delta)])
    | .toolCallEnd i call message => emit (update "toolcall_end" i message [
      ("toolCall", blockJson (.toolCall call))])
    | .toolExecutionStart call =>
      let start ← IO.monoMsNow
      running.modify (·.insert call.id start)
      emit (typed "tool_execution_start" (toolFields call ++ [("args", call.arguments)]))
    | .toolExecutionUpdate call delta =>
      let text := (← partials.get)[call.id]?.getD "" ++ delta
      partials.modify (·.insert call.id text)
      emit (typed "tool_execution_update" (toolFields call ++ [("args", call.arguments),
        ("partialResult", Json.mkObj [("content", toJson ((Tools.text text).map blockJson))])]))
    | .toolExecutionEnd call result =>
      let duration ← (← running.get)[call.id]?.mapM fun start => return (← IO.monoMsNow) - start
      running.modify (·.erase call.id)
      partials.modify (·.erase call.id)
      let fields := [("content", toJson (result.content.map blockJson))] ++ result.details.toList.map ("details", ·)
      let fields := if call.name == "read" && !result.isError then
        let text := ContentBlock.texts result.content
        let image := result.content.find? (fun | .image _ => true | _ => false)
        let structured := image.elim (toJson text) (fun block => (blockJson block).setObjVal! "note" (toJson text))
        fields ++ [("structuredContent", structured)]
      else fields
      emit (typed "tool_execution_end" (toolFields call ++ [("result", Json.mkObj fields),
        ("isError", toJson result.isError)] ++ duration.toList.map ("durationMs", toJson ·)))
    | .start _ | .done _ | .error _ => pure ()

end LeanPi.JsonMode
