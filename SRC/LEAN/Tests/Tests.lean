import CODE.LeanPi.Providers.OpenAICodex
import CODE.LeanPi.Terminal
import Std.Sync.Mutex
import CODE.LeanPi.Compat.Json

open Lean LeanPi

private instance [BEq α] : BEq (Except String α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError s!"Test failed: {label}")

private def testSse : IO Unit := do
  let input := (String.singleton (Char.ofNat 0xfeff) ++
    ": comment\r\nevent: update\r\ndata: hé\r\ndata:  again\r\n\r\n" ++
    "event: ignored\n\ndata\r\rdata: trailing").toUTF8
  let mut state := Sse.empty
  let mut events := #[]
  for byte in input do
    let (next, emitted) := Sse.feed state (ByteArray.empty.push byte)
    state := next
    events := events ++ emitted
  check "SSE split bytes, BOM, multiline data and CRLF" (events == #[
    { event := "update", data := "hé\n again" }, { data := "" }])
  check "SSE EOF flush" (Sse.finish state == some { data := "trailing" })
  check "SSE no duplicate after separator" ((Sse.finish (Sse.feed state "\n\n".toUTF8).1).isNone)
  IO.println "SSE parser passed"

private def testJson : IO Unit := do
  let assistant : Message := .assistant {
    api := "fixture", provider := "fixture", model := "fixture", timestamp := 42
    content := #[
      .text { text := "Hi", textSignature := some "signature" },
      .thinking { thinking := "", redacted := some true, thinkingSignature := some "opaque" },
      .toolCall {
        id := "call_fixture", name := "fixture", arguments := Json.mkObj [("n", toJson (2 : Nat))]
        «namespace» := some "fixture"
      }]
    stopReason := .toolUse
    usage := { input := 9, output := 2, reasoning := some 1, totalTokens := 11 }
  }
  let value := toJson assistant
  check "message wire role" (value.getObjValAs? String "role" == .ok "assistant")
  check "wire stop reason" (value.getObjValAs? String "stopReason" == .ok "toolUse")
  check "assistant JSON round trip" ((Compat.Json.parse value.compress >>= fromJson? (α := Message)) == .ok assistant)
  let samples := [
    "{\"role\":\"system\",\"content\":\"Instructions\",\"timestamp\":42}",
    "{\"role\":\"user\",\"content\":[{\"type\":\"image\",\"data\":\"AA==\",\"mimeType\":\"image/png\"}],\"timestamp\":42}",
    "{\"role\":\"toolResult\",\"toolCallId\":\"call_fixture\",\"toolName\":\"fixture\",\"content\":[],\"isError\":false,\"timestamp\":42}",
    "{\"role\":\"branchSummary\",\"summary\":\"fixture\",\"fromId\":null,\"timestamp\":42}",
    "{\"role\":\"plugin\",\"extra\":true,\"timestamp\":42}"]
  for sample in samples do
    let message ← IO.ofExcept (Compat.Json.parse sample >>= fromJson? (α := Message))
    check "Pi message JSON round trip" ((fromJson? (toJson message) : Except String Message) == .ok message)
  IO.println "Pi JSON round trips passed"

private def testAuth : IO Unit := do
  let some (.oauth oauth) ← Auth.read "leanpi-test" | throw (IO.userError "Missing fixture OAuth")
  check "fixture OAuth expiry" (oauth.expires == 4102444800000)
  let some (.apiKey key) ← Auth.read "fixture-api" | throw (IO.userError "Missing fixture API key")
  check "API key environment interpolation" (key == some "fixture-test-$-!-value")
  let some (.apiKey unset) ← Auth.read "fixture-empty" | throw (IO.userError "Missing empty API key")
  check "optional API key" unset.isNone
  let missing ← Auth.read "fixture-unknown"
  check "missing credential" missing.isNone
  let rejected ← try
    let _ ← Auth.read "fixture-command"
    pure false
  catch _ => pure true
  check "command credential rejected" rejected
  IO.println "Read-only auth fixtures passed"

private def foldFixture (path : System.FilePath) : IO (OpenAICodex.StreamState × Array AgentEvent) := do
  let bytes ← IO.FS.readBinFile path
  let (parser, wire) := Sse.feed Sse.empty bytes
  let wire := (Sse.finish parser).elim wire wire.push
  return wire.foldl (fun (state, events) evt =>
    let (next, emitted) := OpenAICodex.step state evt
    (next, events ++ emitted)) (OpenAICodex.initial 42, #[])

private def testProvider : IO Unit := do
  let some bin := (← IO.appPath).parent | throw (IO.userError "Test executable has no parent directory")
  let fixtures := bin / ".." / ".." / ".." / "testdata"
  let (state, events) ← foldFixture (fixtures / "codex.sse")
  let message := state.message
  let textDeltas := events.toList.filterMap fun evt => match evt with
    | .textDelta idx delta _ => some (idx, delta)
    | _ => none
  check "streamed text deltas" (textDeltas == [(1, "Hi"), (1, "! 👋")])
  check "response metadata" (message.responseId == some "resp_fixture" &&
    message.endTurn == some true && message.stopReason == .stop && message.rawStopReason == some "completed")
  check "usage subtracts cached inputs and includes reasoning" (message.usage.input == 9 &&
    message.usage.cacheRead == 4 && message.usage.cacheWrite == 2 && message.usage.reasoning == some 3 &&
    message.usage.output == 6 && message.usage.totalTokens == 21)
  let #[.thinking thinking, .text text] := message.content |
    throw (IO.userError "Unexpected Codex content blocks")
  check "thinking and encrypted signature" (thinking.thinking == "Plan" &&
    (Compat.Json.parse (thinking.thinkingSignature.getD "") >>= (·.getObjValAs? String "encrypted_content")) == .ok "fixture")
  check "text final content and signature" (text.text == "Hi! 👋" &&
    (Compat.Json.parse (text.textSignature.getD "") >>= (·.getObjValAs? String "id")) == .ok "msg_fixture")
  check "terminal done event" (match events.back? with | some (.done final) => final == message | _ => false)
  let (tools, toolEvents) ← foldFixture (fixtures / "codex-tools.sse")
  let fragments := toolEvents.toList.filterMap fun evt => match evt with
    | .toolCallDelta idx delta _ => some (idx, delta)
    | _ => none
  let joined (index : Nat) := String.join ((fragments.filter (·.1 == index)).map Prod.snd)
  let #[.toolCall lookup, .toolCall custom] := tools.message.content |
    throw (IO.userError "Unexpected tool content blocks")
  check "function call assembly" (lookup.id == "call_fixture|fc_fixture" &&
    lookup.«namespace» == some "test" && Compat.Json.parse (joined 0) == .ok lookup.arguments &&
    lookup.arguments.getObjValAs? String "query" == .ok "hi")
  check "custom tool assembly" (Compat.Json.parse (joined 1) == .ok custom.arguments &&
    custom.arguments.getObjValAs? String "input" == .ok "first\n\"second\"\n")
  check "tool use stop reason" (tools.message.stopReason == .toolUse)
  let (bad, _) := OpenAICodex.step (OpenAICodex.initial 42)
    { data := "{\"type\":\"error\",\"message\":\"sensitive remote error body\"}" }
  check "remote error redaction" (bad.message.errorMessage == some "Codex returned a stream error")
  let (limited, _) := OpenAICodex.step (OpenAICodex.initial 42)
    { data := "{\"type\":\"response.incomplete\",\"response\":{\"status\":\"incomplete\",\"incomplete_details\":{\"reason\":\"max_output_tokens\"}}}" }
  check "incomplete length reason" (limited.message.stopReason == .length)
  IO.println "Codex SSE event mapping passed"

private def testCurl (port : String) : IO Unit := do
  let base := s!"http://127.0.0.1:{port}"
  let payload := ByteArray.mk #[0, 2, 255, 10]
  let req ← Curl.openRequest "PATCH" (base ++ "/pull") #[("x-fixture", "yes")] payload
  try
    check "status unavailable before pull" ((← Curl.status req) == 0)
    let mut bytes := ByteArray.empty
    let mut done := false
    for _ in [:100] do
      match ← Curl.next req 100 with
      | .chunk chunk => bytes := bytes ++ chunk
      | .timeout => pure ()
      | .eof =>
        done := true
        break
    check "complete binary body" (done && bytes.data == (Array.range 80000).map (fun n => (n % 256).toUInt8))
    check "response status" ((← Curl.status req) == 201)
    let headers := String.fromUTF8Lossy (← Curl.headers req)
    check "final response headers" (headers.contains "x-mock: pull\r\n" && !headers.contains "x-early")
    check "stable EOF" (match ← Curl.next req 0 with | .eof => true | _ => false)
  finally Curl.close req
  Curl.close req
  let stall ← Curl.openRequest "GET" (base ++ "/stall")
  try
    check "pull timeout" (match ← Curl.next stall 30 with | .timeout => true | _ => false)
    Curl.abort stall
    let didAbort ← try
      let _ ← Curl.next stall 30
      pure false
    catch _ => pure true
    check "aborted request" didAbort
  finally Curl.close stall
  let broken ← Curl.openRequest "GET" (base ++ "/truncated")
  try
    check "body before transport failure" (match ← Curl.next broken 500 with
      | .chunk b => String.fromUTF8Lossy b == "hi" | _ => false)
    let failed ← try
      let _ ← Curl.next broken 500
      pure false
    catch _ => pure true
    check "truncated response raises transport error" failed
  finally Curl.close broken
  let invalid ← try
    let _ ← Curl.openRequest "GET" base #[("x-header", "value\r\ninjected: yes")]
    pure false
  catch _ => pure true
  check "reject header line breaks" invalid
  IO.println "curl pull, timeout, abort, status, headers, and transport error passed"

private def testTerminal : IO Unit := do
  let seen ← Std.Mutex.new (#[] : Array Terminal.Key)
  let expected := #[.up, .down, .right, .left, .char 'é', .control 3, .escape]
  let caught ← try
    Terminal.withKeys (fun key => seen.atomically (modify (·.push key))) do
      check "PTY size" ((← Terminal.size) == some (80, 24))
      IO.println "terminal ready"
      (← IO.getStdout).flush
      for _ in [:100] do
        if (← seen.atomically get).size >= expected.size then break
        IO.sleep 10
      check "terminal key decoding" ((← seen.atomically get) == expected)
      throw (IO.userError "fixture exception")
    pure false
  catch e => pure (e.toString == "fixture exception")
  check "terminal propagates action exception" caught

def main : List String → IO Unit
  | ["terminal"] => testTerminal
  | [port] => do
    testSse
    testJson
    testAuth
    testProvider
    testCurl port
  | _ => throw (IO.userError "Expected mock server port or terminal")
