import CODE.LeanPi.Providers.HttpStream
import CODE.LeanPi.Compat.Json

namespace LeanPi.OpenAIChat
open Lean Provider.Http

def defaultModel : String := "gpt-6.1-sol"

private def userContent (content : TextOrBlocks) : Json :=
  match content with
  | .text value => toJson value
  | .blocks blocks => toJson (blocks.filterMap fun
    | .text block => some (text block.text)
    | .image block => some (typed "image_url" [("image_url", Json.mkObj [
      ("url", toJson s!"data:{block.mimeType};base64,{block.data}"), ("detail", toJson "auto")])])
    | _ => none)

private def wireMessage (message : Message) : Array Json :=
  match message with
  | .user msg => #[role "user" (userContent msg.content)]
  | .custom msg => #[role "user" (userContent msg.content)]
  | .branchSummary msg => #[role "user" (toJson msg.summary)]
  | .compactionSummary msg => #[role "user" (toJson msg.summary)]
  | .bashExecution msg => if msg.excludeFromContext == some true then #[] else
      #[role "user" (toJson msg.contextText)]
  | .assistant msg =>
    if !replay msg then #[] else
      let tools := msg.content.filterMap fun
        | .toolCall call => some (typed "function" [("id", toJson call.wireId),
            ("function", Json.mkObj [("name", toJson call.name), ("arguments", toJson call.arguments.compress)])])
        | _ => none
      let value := ContentBlock.texts msg.content
      if tools.isEmpty && value.isEmpty then #[] else
        let entry := role "assistant" (if value.isEmpty then .null else toJson value)
        #[if tools.isEmpty then entry else entry.setObjVal! "tool_calls" (toJson tools)]
  | _ => #[]

private def wireMessages (history : Array Message) : Array Json := Id.run do
  let mut messages := #[]
  let mut images := #[]
  for message in history do
    match message with
    | .toolResult msg =>
      let entry := (role "tool" (toJson (ContentBlock.texts msg.content))).setObjVal! "tool_call_id"
        (toJson ((msg.toolCallId.splitOn "|").head!))
      messages := messages.push entry
      images := images ++ msg.content.filter (fun | .image _ => true | _ => false)
    | _ =>
      unless images.isEmpty do
        messages := messages.push (role "user" (userContent (.blocks images)))
        images := #[]
      messages := messages ++ wireMessage message
  unless images.isEmpty do
    messages := messages.push (role "user" (userContent (.blocks images)))
  return messages

private def body (request : ModelRequest) : Json :=
  let messages := wireMessages request.messages
  let messages := if request.systemPrompt.isEmpty then messages
    else #[role "system" (toJson request.systemPrompt)] ++ messages
  let fields := if request.tools.isEmpty then [] else
    [("tools", toJson (request.tools.map fun tool => typed "function" [("function", toJson tool)]))]
  let fields := fields ++ request.thinking.toList.map fun level => ("reasoning_effort", toJson level)
  Json.mkObj ([("model", toJson request.model), ("stream", toJson true), ("messages", .arr messages),
    ("stream_options", Json.mkObj [("include_usage", toJson true)])] ++ fields)

-- Chat requires all tool results before the user message carrying their images.
#guard Id.run do
  let call (id : String) := ContentBlock.toolCall { id, name := "read", arguments := Json.mkObj [] }
  let result (id : String) (content : Array ContentBlock) := Message.toolResult {
    toolCallId := id, toolName := "read", content, isError := false, timestamp := 0 }
  let image := ContentBlock.image { data := "YQ==", mimeType := "image/png" }
  let messages := array (body { model := "", systemPrompt := "", messages := #[
    .assistant {
      api := "", provider := "", model := "", timestamp := 0,
      stopReason := .toolUse, content := #[call "a", call "b"] },
    result "a" #[image], result "b" #[.text { text := "ok" }]] }) "messages"
  return messages.map (str · "role") == #["assistant", "tool", "tool", "user"] &&
    messages.map (str · "tool_call_id") == #["", "a", "b", ""] &&
    (messages[3]?.map (get · "content")) == some (userContent (.blocks #[image]))

private def stopReason : String → StopReason
  | "stop" => .stop
  | "tool_calls" | "function_call" => .toolUse
  | "length" => .length
  | _ => .error

private def usage (json : Json) : Usage :=
  let cacheRead := nat (get json "prompt_tokens_details") "cached_tokens"
  let input := nat json "prompt_tokens" - cacheRead
  let output := nat json "completion_tokens"
  { input, output, cacheRead, totalTokens := nat json "total_tokens"
    reasoning := some (nat (get json "completion_tokens_details") "reasoning_tokens")
    cost := { totalFromProvider := some false } }

private structure PendingCall where
  wireIndex : Nat
  index : Nat
  raw : String := ""
  deriving Inhabited

private def stream (request : ModelRequest) (emit : Emit) (cancelled : BaseIO Bool) : IO Unit := do
  let initial : AssistantMessage := {
    api := "openai-completions"
    provider := request.providerName.getD "openai"
    model := request.model
    timestamp := ← nowMs }
  let message ← IO.mkRef initial
  let pending ← IO.mkRef (#[] : Array PendingCall)
  let textIndex ← IO.mkRef (none : Option Nat)
  let thinkingIndex ← IO.mkRef (none : Option Nat)
  let openRequest := do
    let (url, key) ← urlAndKey "openai" "OPENAI_API_KEY" "OPENAI_BASE_URL" "https://api.openai.com/v1" "/chat/completions" request
    let headers ← requestHeaders #[("authorization", "Bearer " ++ key),
      ("content-type", "application/json"), ("accept", "text/event-stream")] request.headers
    Curl.openRequest "POST" url headers (body request).compress.toUTF8
  receive openRequest message emit cancelled fun data => do
    if data.trimAscii.toString == "[DONE]" then
      let reason := stopReason ((← message.get).rawStopReason.getD "")
      if reason == .error then return ← stop message emit .error "Invalid OpenAI finish reason"
      if let some index ← thinkingIndex.get then
        let current ← message.get
        if let some (.thinking block) := current.content[index]? then
          emit (.thinkingEnd index block.thinking current)
      if let some index ← textIndex.get then
        let current ← message.get
        if let some (.text block) := current.content[index]? then
          emit (.textEnd index block.text current)
      for slot in ← pending.get do
        let some (.toolCall call) := (← message.get).content[slot.index]? |
          return ← stop message emit .error "Invalid OpenAI tool call"
        let arguments := (Compat.Json.parse slot.raw).toOption.filter (·.getObj?.isOk)
        if call.id.isEmpty || call.name.isEmpty || (arguments.isNone && reason != .length) then
          return ← stop message emit .error "Invalid OpenAI tool arguments"
        let call := { call with arguments := arguments.getD (Json.mkObj []) }
        emit (.toolCallEnd slot.index call (← put message slot.index (.toolCall call)))
      return ← stop message emit reason
    let .ok event := Compat.Json.parse data | return ← stop message emit .error "Invalid OpenAI SSE JSON"
    if !(get event "error").isNull then return ← stop message emit .error
    message.modify fun current => { current with
      responseId := (event.getObjValAs? String "id").toOption.or current.responseId
      responseModel := (event.getObjValAs? String "model").toOption.filter
        (fun name => !name.isEmpty && name != request.model) |>.or current.responseModel
      usage := if (get event "usage").isNull then current.usage else usage (get event "usage") }
    let some choice := (array event "choices")[0]? | return false
    if let .ok reason := choice.getObjValAs? String "finish_reason" then
      message.modify fun current => { current with rawStopReason := some reason }
    let delta := get choice "delta"
    let reasoning := (delta.getObjValAs? String "reasoning_content").toOption.getD (str delta "reasoning")
    unless reasoning.isEmpty do
      let index ← match ← thinkingIndex.get with
        | some index => pure index
        | none => do
          let (index, current) ← push message (.thinking { thinking := "" })
          thinkingIndex.set (some index)
          emit (.thinkingStart index current)
          pure index
      if let some (.thinking block) := (← message.get).content[index]? then
        emit (.thinkingDelta index reasoning (← put message index (.thinking { block with thinking := block.thinking ++ reasoning })))
    let value := str delta "content"
    unless value.isEmpty do
      let index ← match ← textIndex.get with
        | some index => pure index
        | none => do
          let (index, current) ← push message (.text { text := "" })
          textIndex.set (some index)
          emit (.textStart index current)
          pure index
      let some (.text block) := (← message.get).content[index]? | return false
      emit (.textDelta index value (← put message index (.text { block with text := block.text ++ value })))
    for call in array delta "tool_calls" do
      let .ok wireIndex := call.getObjValAs? Nat "index" |
        return ← stop message emit .error "OpenAI tool call is missing its index"
      let fn := get call "function"
      let (slotPos, slot) ← match (← pending.get).findIdx? (·.wireIndex == wireIndex) with
        | some pos => pure (pos, (← pending.get)[pos]!)
        | none => do
          let (index, current) ← push message (.toolCall {
            id := str call "id", name := str fn "name", arguments := Json.mkObj [] })
          let pos := (← pending.get).size
          let slot := { wireIndex, index : PendingCall }
          pending.modify (·.push slot)
          emit (.toolCallStart index current)
          pure (pos, slot)
      let some (.toolCall current) := (← message.get).content[slot.index]? |
        return ← stop message emit .error "Invalid OpenAI tool call"
      let fragment := str fn "arguments"
      pending.modify (·.set! slotPos { slot with raw := slot.raw ++ fragment })
      let call := { current with
        id := if current.id.isEmpty then str call "id" else current.id
        name := if current.name.isEmpty then str fn "name" else current.name }
      let current ← put message slot.index (.toolCall call)
      unless fragment.isEmpty do emit (.toolCallDelta slot.index fragment current)
    return false

def provider : Provider where
  stream prompt emit cancelled := do
    stream { model := defaultModel, systemPrompt := "", messages := #[.user { content := .text prompt, timestamp := ← nowMs }] }
      emit cancelled
  streamContext := some stream

end LeanPi.OpenAIChat
