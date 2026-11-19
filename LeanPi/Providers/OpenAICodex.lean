import LeanPi.Auth
import LeanPi.Providers.HttpStream
import LeanPi.Curl
import LeanPi.Sse
import LeanPi.Types
import Std.Time.DateTime.Timestamp

namespace LeanPi.OpenAICodex
open Lean

def model : String := "gpt-5.6-luna"

private def field (value : Json) (key : String) : Json :=
  (value.getObjVal? key).toOption.getD .null

private def str? (value : Json) (key : String) : Option String :=
  (value.getObjValAs? String key).toOption

private def str (value : Json) (key : String) : String :=
  (str? value key).getD ""

private def nat (value : Json) (key : String) : Nat :=
  (value.getObjValAs? Nat key).toOption.getD 0

private def list (value : Json) (key : String) : Array Json :=
  (value.getObjValAs? (Array Json) key).toOption.getD #[]

private def sextet (c : Char) : Option Nat :=
  if 'A' <= c && c <= 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' <= c && c <= 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' <= c && c <= '9' then some (c.toNat - '0'.toNat + 52)
  else if c == '-' || c == '+' then some 62
  else if c == '_' || c == '/' then some 63
  else none

private def decodeBase64 (part : String) : Option ByteArray := do
  let digits := part.toList.takeWhile (· != '=')
  let padding := part.toList.drop digits.length
  if digits.length % 4 == 1 || padding.length > 2 ||
      !padding.all (· == '=') || (!padding.isEmpty && part.toList.length % 4 != 0) then
    return ← none
  let mut bytes := ByteArray.empty
  let mut buffer := 0
  let mut bits := 0
  for c in digits do
    buffer := buffer * 64 + (← sextet c)
    bits := bits + 6
    if bits >= 8 then
      bits := bits - 8
      bytes := bytes.push (buffer / (2 ^ bits)).toUInt8
      buffer := buffer % (2 ^ bits)
  if buffer != 0 then none else some bytes

private def accountId (bearer : String) : Option String := do
  let [_, claim, _] := bearer.splitOn "." | none
  let text ← String.fromUTF8? (← decodeBase64 claim)
  let json ← (Json.parse text).toOption
  (str? (field json "https://api.openai.com/auth") "chatgpt_account_id").filter (! ·.isEmpty)

private def requestBody (prompt : String) : Json := Json.mkObj [
  ("model", toJson model),
  ("store", toJson false),
  ("stream", toJson true),
  ("instructions", toJson "You are a helpful assistant."),
  ("input", toJson #[Json.mkObj [("role", toJson "user"), ("content", toJson #[
    Json.mkObj [("type", toJson "input_text"), ("text", toJson prompt)]])]]),
  ("text", Json.mkObj [("verbosity", toJson "low")]),
  ("include", toJson #["reasoning.encrypted_content"]),
  ("tool_choice", toJson "auto"),
  ("parallel_tool_calls", toJson true),
  ("reasoning", Json.mkObj [("effort", toJson "none")])]

private def wireText (kind text : String) : Json :=
  Json.mkObj [("type", toJson kind), ("text", toJson text)]

private def inputBlock : ContentBlock → Option Json
  | .text block => some (wireText "input_text" block.text)
  | .image block => some (Json.mkObj [
      ("type", toJson "input_image"), ("detail", toJson "auto"),
      ("image_url", toJson s!"data:{block.mimeType};base64,{block.data}")])
  | _ => none

private def userInput (content : TextOrBlocks) : Json :=
  Json.mkObj [("role", toJson "user"), ("content", toJson (content.toBlocks.filterMap inputBlock))]

private def assistantInput (message : AssistantMessage) (model provider : String) : Array Json := Id.run do
  if [StopReason.error, .aborted, .deferred].contains message.stopReason then return #[]
  let sameModel := message.provider == provider && message.model == model
  return message.content.filterMap fun
    | .text block =>
      let signature := (block.textSignature.bind fun sig => (Json.parse sig).toOption).getD .null
      let metadata := if sameModel then
        (["id", "phase"].filterMap fun key => (str? signature key).map fun value => (key, toJson value))
        else []
      some (Json.mkObj ([("type", toJson "message"), ("role", toJson "assistant"), ("status", toJson "completed"),
        ("content", toJson #[(wireText "output_text" block.text).setObjVal! "annotations" (.arr #[])])] ++ metadata))
    | .thinking block => if sameModel then block.thinkingSignature.bind fun sig =>
        (Json.parse sig).toOption.filter (fun item => str item "type" == "reasoning")
      else none
    | .toolCall call =>
      let itemId := (call.id.splitOn "|")[1]?
      let extra := if sameModel then
          (itemId.filter (·.startsWith "fc_")).toList.map (fun id => ("id", toJson id))
        else []
      some (Json.mkObj ([("type", toJson "function_call"), ("call_id", toJson call.wireId),
        ("name", toJson call.name), ("arguments", toJson call.arguments.compress)] ++ extra))
    | _ => none

private def contextBody (request : ModelRequest) (codex : Bool := true) : Json := Id.run do
  let mut input := #[]
  for message in request.messages do
    match message with
    | .user msg => input := input.push (userInput msg.content)
    | .assistant msg => input := input ++ assistantInput msg request.model (request.providerName.getD "openai-codex")
    | .toolResult msg =>
      let output := if msg.content.any (fun | .image _ => true | _ => false) then
          toJson (msg.content.filterMap inputBlock)
        else toJson (ContentBlock.texts msg.content)
      input := input.push (Json.mkObj [("type", toJson "function_call_output"),
        ("call_id", toJson ((msg.toolCallId.splitOn "|").head!)), ("output", output)])
    | .custom msg => input := input.push (userInput msg.content)
    | .branchSummary msg => input := input.push (userInput (.text msg.summary))
    | .compactionSummary msg => input := input.push (userInput (.text msg.summary))
    | .bashExecution msg =>
      unless msg.excludeFromContext == some true do
        input := input.push (userInput (.text s!"$ {msg.command}\n{msg.output}"))
    | _ => pure ()
  let fields := [("model", toJson request.model), ("instructions", toJson request.systemPrompt), ("input", .arr input),
    ("store", toJson false), ("stream", toJson true)]
  let fields := fields ++ if codex then [("text", Json.mkObj [("verbosity", toJson "low")]),
    ("tool_choice", toJson "auto"), ("parallel_tool_calls", toJson true)] else []
  let fields := fields ++ if codex || request.thinking.any (· != "none") then
    [("include", toJson #["reasoning.encrypted_content"])] else []
  let body := Json.mkObj fields
  let thinking := request.thinking.or (if codex && request.providerName.isNone then some "none" else none)
  let body := thinking.elim body fun effort => body.setObjVal! "reasoning"
    (Json.mkObj ([("effort", toJson effort)] ++ if effort == "none" then [] else [("summary", toJson "auto")]))
  let body := if codex then body else request.maxTokens.elim body (fun n => body.setObjVal! "max_output_tokens" (toJson (max 16 n)))
  if request.tools.isEmpty then return body
  return body.setObjVal! "tools" (toJson (request.tools.map fun tool =>
    ((toJson tool).setObjVal! "type" (toJson "function")).setObjVal! "strict" (toJson false)))

private def requestHeaders (bearer account : String) : Array (String × String) := #[
  ("Authorization", "Bearer " ++ bearer), ("chatgpt-account-id", account),
  ("OpenAI-Beta", "responses=experimental"), ("accept", "text/event-stream"),
  ("content-type", "application/json"), ("originator", "pi"), ("user-agent", "pi")]

private inductive ToolInput where
  | json (raw : String)
  | custom (raw : String) (opened closed : Bool)

private structure Slot where
  index : Nat
  toolInput : Option ToolInput := none

structure StreamState where
  message : AssistantMessage
  private slots : Array (Nat × Slot) := #[]
  private reasoningIds : Array (String × Nat) := #[]

def initial (timestamp : Nat) : StreamState :=
  { message := { api := "openai-codex-responses", provider := "openai-codex", model, timestamp } }

private def put (state : StreamState) (index : Nat) (block : ContentBlock) : StreamState :=
  { state with message.content := state.message.content.set! index block }

private def fail (state : StreamState) (message : String) (reason : StopReason := .error) :
    StreamState × Array AgentEvent :=
  let state := { state with message.stopReason := reason, message.errorMessage := some message }
  (state, #[.error state.message])

private def jsonArguments (raw : String) : Option Json := do
  let json ← (Json.parse raw).toOption
  if json.getObj?.isOk then some json else none

private def customArguments (raw : String) : Json :=
  Json.mkObj [("input", toJson raw)]

private def startItem (state : StreamState) (outputIndex : Nat) (item : Json) :
    StreamState × Array AgentEvent := Id.run do
  let index := state.message.content.size
  let kind := str item "type"
  let (block, input) ← match kind with
    | "message" => pure (.text { text := "" }, none)
    | "reasoning" => pure (.thinking { thinking := "" }, none)
    | "function_call" | "custom_tool_call" =>
      let custom := kind == "custom_tool_call"
      let raw := str item (if custom then "input" else "arguments")
      let call := {
        id := str item "call_id" ++ "|" ++ str item "id"
        name := str item "name"
        arguments := if custom then customArguments raw else
          (jsonArguments raw).getD (Json.mkObj [])
        «namespace» := str? item "namespace"
      }
      pure (.toolCall call, some (if custom then .custom raw false false else .json raw))
    | _ => return (state, #[])
  let state := { state with
    message.content := state.message.content.push block
    slots := state.slots.push (outputIndex, { index, toolInput := input })
  }
  let event := match block with
    | .text _ => AgentEvent.textStart index state.message
    | .thinking _ => .thinkingStart index state.message
    | _ => .toolCallStart index state.message
  return (state, #[event])

private def appendText (state : StreamState) (slot : Slot) (delta : String) (thinking : Bool) :
    StreamState × Array AgentEvent :=
  let index := slot.index
  match thinking, state.message.content[index]! with
  | false, .text block =>
    let state := put state index (.text { block with text := block.text ++ delta })
    (state, #[.textDelta index delta state.message])
  | true, .thinking block =>
    let state := put state index (.thinking { block with thinking := block.thinking ++ delta })
    (state, #[.thinkingDelta index delta state.message])
  | _, _ => (state, #[])

private def suffix (before after : String) : String :=
  ((after.dropPrefix? before).map String.Slice.toString).getD ""

private def jsonStringFragment (value : String) : String :=
  let quoted := (Json.str value).compress
  ((quoted.drop 1).dropEnd 1).toString

private def updateTool (state : StreamState) (outputIndex : Nat) (slot : Slot)
    (value : String) (replace finalize : Bool) : StreamState × Array AgentEvent := Id.run do
  let .toolCall call := state.message.content[slot.index]! | return (state, #[])
  let some input := slot.toolInput | return (state, #[])
  let (arguments, nextInput, delta) ← match input with
    | .json raw =>
      let updated := if replace then value else raw ++ value
      -- shortcut: arguments update when a full JSON object parses, until partial JSON is needed by the UI.
      pure ((jsonArguments updated).getD call.arguments, ToolInput.json updated,
        if replace then suffix raw value else value)
    | .custom raw opened closed =>
      let updated := if replace then value else raw ++ value
      if !updated.startsWith raw || (closed && updated != raw) then
        return fail state "Codex changed previously streamed custom tool input"
      if closed then return (state, #[])
      let opening := if opened then "" else "{\"input\":\""
      let text := if opened then suffix raw updated else updated
      let closing := if finalize then "\"}" else ""
      pure (customArguments updated, ToolInput.custom updated true finalize,
        opening ++ jsonStringFragment text ++ closing)
  let state := put state slot.index (.toolCall { call with arguments })
  let state := { state with slots := state.slots.map fun entry =>
    if entry.1 == outputIndex then (outputIndex, { slot with toolInput := some nextInput }) else entry }
  return (state, if delta.isEmpty then #[] else #[.toolCallDelta slot.index delta state.message])

private def endItem (state : StreamState) (outputIndex : Nat) (item : Json) :
    StreamState × Array AgentEvent := Id.run do
  let (state, started) := if state.slots.any (·.1 == outputIndex) then (state, #[])
    else startItem state outputIndex item
  let some (_, slot) := state.slots.find? (·.1 == outputIndex) | return (state, started)
  let index := slot.index
  let (state, endings) ← match state.message.content[index]! with
    | .text block =>
      let text := if (field item "content").isNull then block.text else
        String.join <| (list item "content").toList.map fun part =>
          str part (if str part "type" == "output_text" then "text" else "refusal")
      let sigFields := [("v", toJson (1 : Nat)), ("id", field item "id")]
      let signature := Json.mkObj (sigFields ++
        ((str? item "phase").map (fun phase => ("phase", toJson phase))).toList)
      let state := put state index (.text { text, textSignature := some signature.compress })
      pure (state, #[AgentEvent.textEnd index text state.message])
    | .thinking block =>
      let readText (key : String) :=
        String.intercalate "\n\n" ((list item key).toList.map (str · "text"))
      let summary := readText "summary"
      let content := readText "content"
      let thinking := if !summary.isEmpty then summary else if !content.isEmpty then content else block.thinking
      let state := put state index (.thinking { block with thinking, thinkingSignature := some item.compress })
      let state := { state with reasoningIds := state.reasoningIds.push (str item "id", index) }
      pure (state, #[AgentEvent.thinkingEnd index thinking state.message])
    | .toolCall original =>
      let custom := str item "type" == "custom_tool_call"
      let argument := str? item (if custom then "input" else "arguments")
      let (state, deltas) := if custom || argument.isSome then
          updateTool state outputIndex slot (argument.getD "") argument.isSome custom
        else (state, #[])
      if state.message.stopReason == .error then return (state, started ++ deltas)
      let .toolCall call := state.message.content[index]! | return (state, started)
      let call := { call with «namespace» := (str? item "namespace").or original.«namespace» }
      let state := put state index (.toolCall call)
      let deltas := if custom then deltas else #[]
      pure (state, deltas.push (.toolCallEnd index call state.message))
    | .image _ => pure (state, #[])
  return ({ state with slots := state.slots.filter (·.1 != outputIndex) }, started ++ endings)

private def usage (response : Json) : Usage :=
  let value := field response "usage"
  let details := field value "input_tokens_details"
  let cacheRead := nat details "cached_tokens"
  let cacheWrite := nat details "cache_write_tokens"
  let inputTokens := nat value "input_tokens"
  let input := inputTokens - cacheRead - cacheWrite
  let output := nat value "output_tokens"
  let large := inputTokens > 272000
  let estimate (tokens : Nat) (rate : Float) := tokens.toFloat * rate / 1000000
  let inCost := estimate input (if large then 0.4 else 0.2)
  let outCost := estimate output (if large then 1.8 else 1.2)
  let readCost := estimate cacheRead (if large then 0.04 else 0.02)
  let writeCost := estimate cacheWrite (if large then 0.5 else 0.25)
  { input, output, cacheRead, cacheWrite, totalTokens := nat value "total_tokens"
    reasoning := some (nat (field value "output_tokens_details") "reasoning_tokens")
    cost := { input := inCost, output := outCost, cacheRead := readCost, cacheWrite := writeCost
              total := inCost + outCost + readCost + writeCost } }

private def complete (state : StreamState) (response : Json) :
    StreamState × Array AgentEvent := Id.run do
  let mut state := state
  for item in list response "output" do
    if str item "type" == "reasoning" && !(field item "encrypted_content").isNull then
      if let some (_, index) := state.reasoningIds.find? (·.1 == str item "id") then
        if let .thinking block := state.message.content[index]! then
          if let .ok saved := Json.parse (block.thinkingSignature.getD "") then
            if (field saved "encrypted_content").isNull then
              let saved := saved.setObjVal! "encrypted_content" (field item "encrypted_content")
              state := put state index (.thinking { block with thinkingSignature := some saved.compress })
  let incompleteReason := str? (field response "incomplete_details") "reason"
  let status := (str? response "status").filter fun s =>
    ["completed", "incomplete", "failed", "cancelled", "queued", "in_progress"].contains s
  let rawStopReason := status.map fun s => incompleteReason.elim s (fun r => s ++ "." ++ r)
  let hasTool := state.message.content.any fun b => match b with | .toolCall _ => true | _ => false
  let stopReason : StopReason := match status with
    | some "incomplete" => if incompleteReason == some "max_output_tokens" then .length else .error
    | some "failed" | some "cancelled" => .error
    | _ => if hasTool then .toolUse else .stop
  let unfinished := state.slots.any (·.2.toolInput.isSome)
  state := { state with
    message.responseId := (str? response "id").or state.message.responseId
    message.responseModel := (str? response "model").or state.message.responseModel
    message.endTurn := (response.getObjValAs? Bool "end_turn").toOption
    message.rawStopReason := rawStopReason
    message.usage := if (field response "usage").isNull then state.message.usage else usage response
    message.stopReason := stopReason
  }
  if stopReason == .error then return fail state "Codex response did not complete"
  if stopReason == .toolUse && unfinished then return fail state "Codex returned an unfinished tool call"
  return (state, #[.done state.message])

/-- Map one wire event and carry partial assistant content between events. -/
def step (state : StreamState) (event : Sse.Event) : StreamState × Array AgentEvent := Id.run do
  if state.message.stopReason != .pending then return (state, #[])
  let data := event.data.trimAscii.toString
  if data.isEmpty || data == "[DONE]" then return (state, #[])
  let .ok json := Json.parse data | return fail state "Invalid Codex SSE JSON"
  let kind := (str? json "type").getD event.event
  let response := field json "response"
  let item := field json "item"
  if kind == "response.created" then
    return ({ state with message.responseId := str? response "id"
                         message.responseModel := str? response "model" }, #[])
  if kind == "error" || kind == "response.failed" then
    return fail state "Codex returned a stream error"
  if ["response.completed", "response.done", "response.incomplete"].contains kind then
    if response.getObj?.isOk then return complete state response
    return fail state "Invalid Codex terminal response"
  let .ok index := json.getObjValAs? Nat "output_index" | return (state, #[])
  if kind == "response.output_item.added" then
    if state.slots.any (·.1 == index) then return (state, #[])
    return startItem state index item
  if kind == "response.output_item.done" then return endItem state index item
  let some (_, slot) := state.slots.find? (·.1 == index) | return (state, #[])
  let delta := str json "delta"
  match kind with
  | "response.output_text.delta" | "response.refusal.delta" => return appendText state slot delta false
  | "response.reasoning_summary_text.delta" | "response.reasoning_text.delta" =>
    return appendText state slot delta true
  | "response.reasoning_summary_part.done" => return appendText state slot "\n\n" true
  | "response.function_call_arguments.delta" | "response.custom_tool_call_input.delta" =>
    return updateTool state index slot delta false false
  | "response.function_call_arguments.done" =>
    return updateTool state index slot (str json "arguments") true false
  | "response.custom_tool_call_input.done" =>
    let input := str? json "input"
    return updateTool state index slot (input.getD "") input.isSome true
  | _ => return (state, #[])

private def connect (body : Json) (baseUrl : Option String := none)
    (extraHeaders : Array (String × String) := #[]) : IO Curl.Request := do
  let now ← nowMs
  let mockPort ← IO.getEnv "LEANPI_TEST_PORT"
  let (url, provider) ← match mockPort with
    | none => pure (← Provider.Http.endpoint (baseUrl.getD "https://chatgpt.com/backend-api") "/codex/responses", "openai-codex")
    | some value =>
      let some port := value.toNat? | throw (IO.userError "Invalid mock server port")
      unless port > 0 && port < 65536 do throw (IO.userError "Invalid mock server port")
      if ((← IO.getEnv "PI_CODING_AGENT_DIR").getD "").isEmpty then
        throw (IO.userError "Mock mode requires a fixture agent directory")
      pure (s!"http://127.0.0.1:{port}/backend-api/codex/responses", "leanpi-test")
  let some credential ← Auth.read provider | throw (IO.userError "Codex credential missing from auth.json")
  let bearer ← match credential with
    | .oauth oauth =>
      if oauth.expires <= now then throw (IO.userError "Codex OAuth credential expired")
      pure oauth.access
    | .apiKey (some key) => pure key
    | .apiKey none => throw (IO.userError "Codex API key is unavailable")
  let some account := accountId bearer | throw (IO.userError "Codex credential has no account ID")
  if mockPort.isSome && !(bearer.startsWith "leanpi-test." && bearer.endsWith ".invalid" &&
      account == "leanpi-test") then
    throw (IO.userError "Mock mode requires a synthetic credential")
  let headers ← Provider.Http.requestHeaders (requestHeaders bearer account) (if mockPort.isSome then #[] else extraHeaders)
  Curl.openRequest "POST" url headers body.compress.toUTF8

private def publish (emit : AgentEvent → IO Unit) (state : IO.Ref StreamState)
    (result : StreamState × Array AgentEvent) : IO Unit := do
  state.set result.1
  result.2.forM emit

private def receive (req : Curl.Request) (cancelled : BaseIO Bool)
    (emit : AgentEvent → IO Unit) (state : IO.Ref StreamState) : IO Unit := do
  let mut parser := Sse.empty
  let mut started := false
  while (← state.get).message.stopReason == .pending do
    if ← cancelled then
      Curl.abort req
      return ← publish emit state (fail (← state.get) "Request aborted" .aborted)
    let pulled ← try Curl.next req 100 catch _ =>
      if ← cancelled then
        Curl.abort req
        return ← publish emit state (fail (← state.get) "Request aborted" .aborted)
      return ← publish emit state (fail (← state.get) "Codex HTTP transfer failed")
    if ← cancelled then continue
    unless started do
      let status ← Curl.status req
      if status != 0 then
        if status < 200 || status >= 300 then
          return ← publish emit state (fail (← state.get) s!"Codex returned HTTP {status}")
        emit (.start (← state.get).message)
        started := true
    match pulled with
    | .timeout => pure ()
    | .chunk bytes =>
      let (next, events) := Sse.feed parser bytes
      let maxEventBytes := 8 * 1024 * 1024
      if next.pendingBytes > maxEventBytes || events.any (·.data.utf8ByteSize > maxEventBytes) then
        return ← publish emit state (fail (← state.get) "Codex SSE event is too large")
      parser := next
      for event in events do
        publish emit state (step (← state.get) event)
    | .eof =>
      if let some event := Sse.finish parser then publish emit state (step (← state.get) event)
      if (← state.get).message.stopReason == .pending then
        publish emit state (fail (← state.get) "Codex stream ended before a terminal response")

private def streamBody (modelId : String) (openRequest : IO Curl.Request) (emit : AgentEvent → IO Unit)
    (cancelled : BaseIO Bool) (name : String := "openai-codex") (api : String := "openai-codex-responses") : IO Unit := do
  let start := initial (← nowMs)
  let state ← IO.mkRef { start with message.model := modelId, message.provider := name, message.api := api }
  let req ← try openRequest catch e =>
    return ← publish emit state (fail (← state.get) e.toString)
  try receive req cancelled emit state
  finally Curl.close req

def provider : Provider where
  stream prompt emit cancelled := streamBody model (connect (requestBody prompt)) emit cancelled
  streamContext := some fun request emit cancelled =>
    streamBody request.model (connect (contextBody request) request.baseUrl request.headers) emit cancelled

private def responsesStream (request : ModelRequest) (emit : AgentEvent → IO Unit)
    (cancelled : BaseIO Bool) : IO Unit := do
  let openRequest := do
    let (url, key) ← Provider.Http.urlAndKey "openai" "OPENAI_API_KEY" "OPENAI_BASE_URL"
      "https://api.openai.com/v1" "/responses" request
    let headers ← Provider.Http.requestHeaders #[("authorization", "Bearer " ++ key),
      ("content-type", "application/json"), ("accept", "text/event-stream")] request.headers
    Curl.openRequest "POST" url headers (contextBody request false).compress.toUTF8
  streamBody request.model openRequest emit cancelled (request.providerName.getD "openai") "openai-responses"

def responsesProvider : Provider where
  stream prompt emit cancelled := do
    responsesStream { model, systemPrompt := "", messages := #[.user { content := .text prompt, timestamp := ← nowMs }] }
      emit cancelled
  streamContext := some responsesStream

end LeanPi.OpenAICodex
