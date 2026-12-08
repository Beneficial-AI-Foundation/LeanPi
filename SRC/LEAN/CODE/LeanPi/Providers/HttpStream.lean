import CODE.LeanPi.Auth
import CODE.LeanPi.Curl
import CODE.LeanPi.Sse
import CODE.LeanPi.Types

namespace LeanPi.Provider.Http
open Lean

def get (json : Json) (name : String) : Json :=
  (json.getObjVal? name).toOption.getD .null

def str (json : Json) (name : String) : String :=
  (json.getObjValAs? String name).toOption.getD ""

def nat (json : Json) (name : String) : Nat :=
  (json.getObjValAs? Nat name).toOption.getD 0

def array (json : Json) (name : String) : Array Json :=
  (json.getObjValAs? (Array Json) name).toOption.getD #[]

def typed (tag : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("type", toJson tag) :: fields)

def text (value : String) : Json := typed "text" [("text", toJson value)]

def role (name : String) (content : Json) : Json :=
  Json.mkObj [("role", toJson name), ("content", content)]

def endpoint (url path : String) : IO String := do
  let authority := (((url.drop 7).toString.splitOn "/").head!).splitOn ":"
  let loopback := url.startsWith "http://" &&
    ["127.0.0.1", "localhost"].contains authority.head! && (match authority with
      | [_] => true
      | [_, port] => port.toNat?.any (fun n => n > 0 && n < 65536)
      | _ => false)
  unless url.startsWith "https://" || loopback do
    throw (IO.userError "Provider base URL must use HTTPS or local HTTP")
  return (url.dropEnd (if url.endsWith "/" then 1 else 0)).toString ++ path

def urlAndKey (provider envKey envUrl defaultUrl path : String)
    (request : ModelRequest := { model := "", systemPrompt := "", messages := #[] }) : IO (String × String) := do
  if let some value ← IO.getEnv "LEANPI_TEST_PORT" then
    let some port := value.toNat? | throw (IO.userError "Invalid mock server port")
    if port == 0 || port >= 65536 || ((← IO.getEnv "PI_CODING_AGENT_DIR").getD "").isEmpty then
      throw (IO.userError "Mock mode requires a valid port and fixture agent directory")
    return (s!"http://127.0.0.1:{port}{path}", "leanpi-fixture-key")
  let url ← endpoint (request.baseUrl.getD ((← IO.getEnv envUrl).getD defaultUrl)) path
  let name := request.providerName.getD provider
  let env ← if name == provider then IO.getEnv envKey else pure none
  let key ← if request.providerName.isNone && (env.filter (! ·.isEmpty)).isSome then pure env
    else do
      let stored ← Auth.read name
      let key := match stored with | some (.apiKey key) => key | _ => none
      pure (key.or (request.apiKey.or env))
  let some key := key.filter (! ·.isEmpty) | throw (IO.userError s!"No API key configured for {name}")
  return (url, key)

def requestHeaders (builtin custom : Array (String × String)) : IO (Array (String × String)) := do
  for (name, value) in custom do
    unless !name.isEmpty && name.toList.all (fun c => c.isAlphanum || c == '-') &&
        value.toList.all (fun c => c >= ' ' && c != '\x7f') do
      throw (IO.userError "Invalid provider header")
  return builtin.filter (fun (name, _) => !custom.any (fun pair => pair.1.toLower == name.toLower)) ++ custom

abbrev Emit := AgentEvent → IO Unit

def receive (openRequest : IO Curl.Request) (message : IO.Ref AssistantMessage) (emit : Emit)
    (cancelled : BaseIO Bool) (step : String → IO Bool) : IO Unit := do
  let fail (error : String) (reason : StopReason := .error) := do
    let result := { (← message.get) with stopReason := reason, errorMessage := some error }
    emit (.error result)
  let req ← try openRequest catch error =>
    return ← fail error.toString
  try
    let mut parser := Sse.empty
    let mut started := false
    repeat
      if ← cancelled then
        Curl.abort req
        return ← fail "Request aborted" .aborted
      let pulled ← try Curl.next req 100 catch _ =>
        return ← fail "Provider HTTP transfer failed"
      if ← cancelled then continue
      unless started do
        let status ← Curl.status req
        if status != 0 then
          if status < 200 || status >= 300 then
            return ← fail s!"Provider returned HTTP {status}"
          emit (.start (← message.get))
          started := true
      match pulled with
      | .timeout => pure ()
      | .chunk bytes =>
        let (next, events) := Sse.feed parser bytes
        let limit := 8 * 1024 * 1024
        if next.pendingBytes > limit || events.any (·.data.utf8ByteSize > limit) then
          return ← fail "Provider SSE event is too large"
        parser := next
        for event in events do
          if ← step event.data then return
      | .eof =>
        if let some event := Sse.finish parser then
          if ← step event.data then return
        return ← fail "Provider stream ended before a terminal response"
  finally
    Curl.close req

def put (message : IO.Ref AssistantMessage) (index : Nat) (block : ContentBlock) : IO AssistantMessage := do
  let current ← message.get
  let result := { current with content := current.content.set! index block }
  message.set result
  return result

def push (message : IO.Ref AssistantMessage) (block : ContentBlock) : IO (Nat × AssistantMessage) := do
  let current ← message.get
  let result := { current with content := current.content.push block }
  message.set result
  return (current.content.size, result)

def stop (message : IO.Ref AssistantMessage) (emit : Emit) (reason : StopReason)
    (error : String := "Provider returned a stream error") : IO Bool := do
  let result := { (← message.get) with
    stopReason := reason
    errorMessage := if reason == .error then some error else none }
  emit (if reason == .error then .error result else .done result)
  return true

def replay (message : AssistantMessage) : Bool :=
  ![StopReason.error, .aborted, .deferred].contains message.stopReason

end LeanPi.Provider.Http
