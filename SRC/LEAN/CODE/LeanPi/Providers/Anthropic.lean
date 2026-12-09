import CODE.LeanPi.Providers.HttpStream
import CODE.LeanPi.Compat.Json

namespace LeanPi.Anthropic
open Lean Provider.Http

def defaultModel : String := "claude-opus-5-5"

private def inputBlock : ContentBlock → Option Json
  | .text block => some (text (if block.text.isEmpty then " " else block.text))
  | .image block => some (typed "image" [("source", typed "base64"
      [("media_type", toJson block.mimeType), ("data", toJson block.data)])])
  | _ => none

private def messages (request : ModelRequest) : Array Json := Id.run do
  let mut result := #[]
  let mut toolResults := #[]
  for item in request.messages do
    if let .toolResult msg := item then
      toolResults := toolResults.push (typed "tool_result" [("tool_use_id", toJson ((msg.toolCallId.splitOn "|").head!)),
        ("is_error", toJson msg.isError), ("content", toJson (msg.content.filterMap inputBlock))])
      continue
    unless toolResults.isEmpty do
      result := result.push (role "user" (.arr toolResults))
      toolResults := #[]
    match item with
    | .assistant msg =>
      if replay msg then
        let blocks := msg.content.filterMap fun
          | .toolCall call => some (typed "tool_use" [("id", toJson call.wireId),
              ("name", toJson call.name), ("input", call.arguments)])
          | block => inputBlock block
        unless blocks.isEmpty do
          result := result.push (role "assistant" (.arr blocks))
    | .user msg => result := result.push (role "user" (.arr (msg.content.toBlocks.filterMap inputBlock)))
    | .custom msg => result := result.push (role "user" (.arr (msg.content.toBlocks.filterMap inputBlock)))
    | .branchSummary msg => result := result.push (role "user" (toJson msg.summary))
    | .compactionSummary msg => result := result.push (role "user" (toJson msg.summary))
    | .bashExecution msg =>
      unless msg.excludeFromContext == some true do
        result := result.push (role "user" (.arr #[text msg.contextText]))
    | _ => pure ()
  unless toolResults.isEmpty do result := result.push (role "user" (.arr toolResults))
  return result

private def body (request : ModelRequest) : Json :=
  let tools := request.tools.map fun tool => Json.mkObj [("name", toJson tool.name),
    ("description", toJson tool.description), ("input_schema", tool.parameters)]
  let fields := if tools.isEmpty then [] else [("tools", toJson tools)]
  let maxTokens := request.maxTokens.getD 8192
  let thinking := match request.thinking with
    | none => []
    | some level => if request.adaptiveThinking then
        [("thinking", typed "adaptive" []), ("output_config", Json.mkObj [("effort", toJson level)])]
      else
        let budget := match level with
          | "minimal" => 1024 | "low" => 2048 | "medium" => 8192 | _ => 16384
        if maxTokens <= 1024 then [] else
          [("thinking", typed "enabled" [("budget_tokens", toJson (min (maxTokens - 1) budget))])]
  Json.mkObj ([("model", toJson request.model), ("system", toJson request.systemPrompt),
    ("max_tokens", toJson maxTokens), ("stream", toJson true), ("messages", .arr (messages request))] ++ fields ++ thinking)

private def stopReason : String → StopReason
  | "end_turn" | "stop_sequence" => .stop
  | "tool_use" => .toolUse
  | "max_tokens" | "model_context_window_exceeded" => .length
  | _ => .error

private def usage (prior : Usage) (json : Json) : Usage :=
  let value key previous := (json.getObjValAs? Nat key).toOption.getD previous
  let input := value "input_tokens" prior.input
  let output := value "output_tokens" prior.output
  let cacheRead := value "cache_read_input_tokens" prior.cacheRead
  let cacheWrite := value "cache_creation_input_tokens" prior.cacheWrite
  { input, output, cacheRead, cacheWrite, totalTokens := input + output + cacheRead + cacheWrite }

private def stream (request : ModelRequest) (emit : Emit) (cancelled : BaseIO Bool) : IO Unit := do
  let initial : AssistantMessage := {
    api := "anthropic-messages"
    provider := request.providerName.getD "anthropic"
    model := request.model
    timestamp := ← nowMs }
  let message ← IO.mkRef initial
  let slots ← IO.mkRef (#[] : Array (Nat × Nat))
  let pending ← IO.mkRef (#[] : Array (Nat × String))
  let openRequest := do
    let (url, key) ← urlAndKey "anthropic" "ANTHROPIC_API_KEY" "ANTHROPIC_BASE_URL" "https://api.anthropic.com" "/v1/messages" request
    let headers ← requestHeaders #[("x-api-key", key), ("anthropic-version", "2023-06-01"),
      ("content-type", "application/json"), ("accept", "text/event-stream")] request.headers
    Curl.openRequest "POST" url headers (body request).compress.toUTF8
  receive openRequest message emit cancelled fun data => do
    let .ok event := Compat.Json.parse data | return ← stop message emit .error "Invalid Anthropic SSE JSON"
    let kind := str event "type"
    if kind == "error" then return ← stop message emit .error
    if kind == "message_start" then
      let value := get event "message"
      message.modify fun msg => { msg with
        usage := usage msg.usage (get value "usage")
        responseId := (value.getObjValAs? String "id").toOption
        responseModel := (value.getObjValAs? String "model").toOption }
      return false
    if kind == "message_delta" then
      let reason := str (get event "delta") "stop_reason"
      message.modify fun msg => { msg with
        rawStopReason := if reason.isEmpty then msg.rawStopReason else some reason
        usage := usage msg.usage (get event "usage") }
      return false
    if kind == "message_stop" then
      if !(← pending.get).isEmpty then return ← stop message emit .error "Anthropic returned an unfinished tool call"
      return ← stop message emit (stopReason ((← message.get).rawStopReason.getD ""))
    if kind == "ping" then return false
    let .ok wireIndex := event.getObjValAs? Nat "index" | return false
    if kind == "content_block_start" then
      let value := get event "content_block"
      let blockKind := str value "type"
      let block : ContentBlock ← match blockKind with
        | "text" => pure (.text { text := str value "text" })
        | "thinking" => pure (.thinking { thinking := str value "thinking" })
        | "tool_use" => pure (.toolCall {
            id := str value "id", name := str value "name", arguments := get value "input" })
        | _ => return false
      let (index, current) ← push message block
      slots.modify (·.push (wireIndex, index))
      match block with
      | .text _ => emit (.textStart index current)
      | .thinking _ => emit (.thinkingStart index current)
      | .toolCall _ =>
        pending.modify (·.push (index, ""))
        emit (.toolCallStart index current)
      | _ => pure ()
      return false
    let some (_, index) := (← slots.get).find? (·.1 == wireIndex) | return false
    let some block := (← message.get).content[index]? | return false
    if kind == "content_block_stop" then
      slots.modify (·.filter (·.1 != wireIndex))
      match block with
      | .text block => emit (.textEnd index block.text (← message.get))
      | .thinking block => emit (.thinkingEnd index block.thinking (← message.get))
      | .toolCall call =>
        let raw := (((← pending.get).find? (·.1 == index)).map Prod.snd).getD ""
        pending.modify (·.filter (·.1 != index))
        let parsed := if raw.isEmpty then .ok call.arguments else Compat.Json.parse raw
        let .ok arguments := parsed | return ← stop message emit .error "Invalid Anthropic tool arguments"
        unless arguments.getObj?.isOk do return ← stop message emit .error "Invalid Anthropic tool arguments"
        let call := { call with arguments }
        emit (.toolCallEnd index call (← put message index (.toolCall call)))
      | _ => pure ()
    else if kind == "content_block_delta" then
      let delta := get event "delta"
      match block, str delta "type" with
      | .text block, "text_delta" =>
        let value := str delta "text"
        emit (.textDelta index value (← put message index (.text { block with text := block.text ++ value })))
      | .thinking block, "thinking_delta" =>
        let value := str delta "thinking"
        emit (.thinkingDelta index value (← put message index (.thinking { block with thinking := block.thinking ++ value })))
      | .thinking block, "signature_delta" =>
        let _ ← put message index (.thinking { block with thinkingSignature := some (str delta "signature") })
      | .toolCall _, "input_json_delta" =>
        let value := str delta "partial_json"
        pending.modify (·.map fun pair => if pair.1 == index then (index, pair.2 ++ value) else pair)
        emit (.toolCallDelta index value (← message.get))
      | _, _ => pure ()
    return false

def provider : Provider where
  stream prompt emit cancelled := do
    stream { model := defaultModel, systemPrompt := "", messages := #[.user { content := .text prompt, timestamp := ← nowMs }] }
      emit cancelled
  streamContext := some stream

end LeanPi.Anthropic
