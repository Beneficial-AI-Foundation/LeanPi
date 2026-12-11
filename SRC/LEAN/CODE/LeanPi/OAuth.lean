import CODE.LeanPi.Auth
import CODE.LeanPi.Curl
import CODE.LeanPi.Terminal
import Std.Http.Server
import CODE.LeanPi.Compat.Json

namespace LeanPi.OAuth
open Lean Std Std.Http

private def clientId := "app_EMoamEEZ73f0CkXaXp7hrann"
private def authOrigin := "https://auth.openai.com"
private def callbackPath := "/auth/callback"
private def callbackPort : UInt16 := 1455
private def redirectUri := "http://localhost:1455/auth/callback"

def providerId := "openai-codex"

def extraIndex (provider : String) : Option Nat := do
  let stem := providerId ++ "-"
  unless provider.startsWith stem do none
  let suffix := (provider.drop stem.length).toString
  let index ← suffix.toNat?
  if index >= 2 && suffix == toString index then some index else none

def isProvider (provider : String) : Bool :=
  provider == providerId || (extraIndex provider).isSome

def displayName (provider : String) : String :=
  (extraIndex provider).elim "OpenAI Codex" (fun index => s!"ChatGPT Codex #{index}")

private def alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList.toArray

private def base64Url (bytes : ByteArray) : String := Id.run do
  let mut result := ""
  let mut buffer := 0
  let mut bits := 0
  for byte in bytes do
    buffer := buffer * 256 + byte.toNat
    bits := bits + 8
    while bits >= 6 do
      bits := bits - 6
      result := result.push alphabet[buffer / (2 ^ bits)]!
      buffer := buffer % (2 ^ bits)
  if bits != 0 then result := result.push alphabet[buffer * (2 ^ (6 - bits))]!
  return result

private def decodeBase64 (part : String) : Option ByteArray := do
  let digits := part.toList.takeWhile (· != '=')
  let padding := part.toList.drop digits.length
  if digits.length % 4 == 1 || padding.length > 2 ||
      !padding.all (· == '=') || (!padding.isEmpty && part.length % 4 != 0) then
    return ← none
  let mut bytes := ByteArray.empty
  let mut buffer := 0
  let mut bits := 0
  for c in digits do
    let c := if c == '+' then '-' else if c == '/' then '_' else c
    buffer := buffer * 64 + (← alphabet.findIdx? (· == c))
    bits := bits + 6
    if bits >= 8 then
      bits := bits - 8
      bytes := bytes.push (buffer / (2 ^ bits)).toUInt8
      buffer := buffer % (2 ^ bits)
  if buffer != 0 then none else some bytes

def accountId (bearer : String) : Option String := do
  let [_, claim, _] := bearer.splitOn "." | none
  let text ← String.fromUTF8? (← decodeBase64 claim)
  let json ← (Compat.Json.parse text).toOption
  let auth ← (json.getObjVal? "https://api.openai.com/auth").toOption
  (auth.getObjValAs? String "chatgpt_account_id").toOption.filter (! ·.isEmpty)

def challenge (verifier : String) : IO String := do
  let child ← IO.Process.spawn {
    cmd := "/usr/bin/openssl", args := #["dgst", "-sha256", "-binary"],
    stdin := .piped, stdout := .piped, stderr := .null }
  let child ← do
    let (stdin, child) ← child.takeStdin
    stdin.putStr verifier
    stdin.flush
    pure child
  let digest ← child.stdout.readBinToEnd
  unless (← child.wait) == 0 && digest.size == 32 do
    throw (IO.userError "Could not generate the OAuth challenge")
  return base64Url digest

private def form (params : List (String × String)) : String :=
  let encode (value : String) := URI.EncodedQueryString.encode value fun byte =>
    let c := Char.ofNat byte.toNat
    c.isAlphanum || "*-._".contains c
  String.intercalate "&" <| params.map fun (k, v) =>
    s!"{encode k}={encode v}"

private def authorizationUrl (origin codeChallenge state : String) : String :=
  origin ++ "/oauth/authorize?" ++ form [
    ("response_type", "code"), ("client_id", clientId), ("redirect_uri", redirectUri),
    ("scope", "openid profile email offline_access"), ("code_challenge", codeChallenge),
    ("code_challenge_method", "S256"), ("state", state), ("id_token_add_organizations", "true"),
    ("codex_cli_simplified_flow", "true"), ("originator", "pi")]

/-- Test mode accepts only a loopback port and an isolated synthetic fixture directory. -/
def testPort : IO (Option Nat) := do
  let some value ← IO.getEnv "LEANPI_TEST_OAUTH_PORT" | return none
  let some port := value.toNat? | throw (IO.userError "Invalid mock OAuth port")
  unless port > 0 && port < 65536 do throw (IO.userError "Invalid mock OAuth port")
  let temp ← IO.FS.realPath "/tmp"
  let dir ← IO.FS.realPath (← Auth.agentDir)
  let invalid := IO.userError "Mock OAuth requires an isolated fixture directory"
  let some name := dir.fileName | throw invalid
  unless dir.parent == some temp && name.startsWith "leanpi-oauth-" && (← dir.isDir) do
    throw invalid
  let path := dir / "auth.json"
  if ← path.pathExists then
    unless (← IO.FS.realPath path) == path do throw invalid
  return some port

private def origin (mockPort : Option Nat) : String :=
  match mockPort with
  | some port => s!"http://127.0.0.1:{port}"
  | none => authOrigin

def syntheticBearer (bearer account : String) : Bool :=
  bearer.startsWith "leanpi-test." && bearer.endsWith ".invalid" && account == "leanpi-test"

private def requestTokens (mockPort : Option Nat) (params : List (String × String))
    (operation : String) (poll : IO Unit) : IO Auth.OAuthCredentials := do
  let req ← Curl.openRequest "POST" (origin mockPort ++ "/oauth/token")
    #[("Content-Type", "application/x-www-form-urlencoded")] (form params).toUTF8
  let failed := s!"OpenAI Codex token {operation} failed"
  let invalid := IO.userError s!"Invalid OpenAI Codex token {operation} response"
  let payload ← try
    let deadline := (← IO.monoMsNow) + 15000
    let mut body := ByteArray.empty
    repeat
      poll
      if (← IO.monoMsNow) >= deadline then throw (IO.userError (failed ++ " (timeout)"))
      let data ← try Curl.next req 100 catch _ => throw (IO.userError failed)
      let status ← Curl.status req
      if status != 0 && (status < 200 || status >= 300) then
        throw (IO.userError s!"{failed} (HTTP {status})")
      match data with
      | .timeout => pure ()
      | .eof => break
      | .chunk bytes =>
        if body.size + bytes.size > 65536 then throw invalid
        body := body ++ bytes
    pure body
  finally Curl.close req
  let some text := String.fromUTF8? payload | throw invalid
  let .ok json := Compat.Json.parse text | throw invalid
  let .ok access := json.getObjValAs? String "access_token" | throw invalid
  let .ok refresh := json.getObjValAs? String "refresh_token" | throw invalid
  let .ok expiresIn := json.getObjValAs? Nat "expires_in" | throw invalid
  let some account := accountId access | throw invalid
  unless !refresh.isEmpty && expiresIn > 0 do throw invalid
  if mockPort.isSome && !(syntheticBearer access account && refresh.startsWith "fixture-") then
    throw invalid
  return { access, refresh, expires := (← Auth.nowMs) + expiresIn * 1000, accountId := some account }

private def needsRefresh (credential : Auth.OAuthCredentials)
    (rejected : Option Auth.OAuthCredentials) : IO Bool := do
  if let some old := rejected then
    return credential.access == old.access && credential.refresh == old.refresh
  return credential.expires <= (← Auth.nowMs) + 5 * 60 * 1000

def fresh (provider : String) (rejected : Option Auth.OAuthCredentials) (cancelled : BaseIO Bool)
    : IO (Option Auth.Credential) := do
  let mockPort ← testPort
  let credential ← Auth.readLocked provider cancelled
  let some (.oauth oauth) := credential | return credential
  unless ← needsRefresh oauth rejected do return credential
  let refreshed ← Auth.refreshOAuth provider cancelled (needsRefresh · rejected) fun current renew => do
    if mockPort.isSome && !(current.refresh.startsWith "fixture-" &&
        syntheticBearer current.access ((accountId current.access).getD "")) then
      throw (IO.userError "Mock OAuth requires a synthetic credential")
    requestTokens mockPort [
      ("grant_type", "refresh_token"), ("refresh_token", current.refresh), ("client_id", clientId)
    ] "refresh" renew
  return refreshed.map .oauth

private def parameter (query : URI.Query) (key : String) : Option String := do
  let (_, value) ← query.toArray.find? fun (name, _) => name.decode == some key
  return (value.map fun encoded => encoded.decode.getD "�").getD ""

private def parseManual (input : String) : Option String × Option String := Id.run do
  let value := input.trimAscii.toString
  let fromQuery := fun query => (parameter query "code", parameter query "state")
  if let some uri := URI.parse? value then
    return fromQuery (uri.query.getD URI.Query.empty)
  if let code :: state :: _ := value.splitOn "#" then
    return (some code, some state)
  if value.contains "code=" then
    return fromQuery ((RequestTarget.parse? ("/?" ++ value)).map (·.query) |>.getD URI.Query.empty)
  return (some value, none)

private abbrev LoginResult := Std.Mutex (Option (Except String String))

private def claim (result : LoginResult) (input : Except String String) : BaseIO Bool :=
  result.atomically do
    if (← get).isSome then return false
    set (some input)
    return true

/-- The HTTP-date form from RFC 9110, as Lean 4.36's `DateTime.toHTTPDateString` writes it. -/
private def httpDate : Time.GenericFormat (.only .GMT) :=
  datespec("eee, dd MMM uuuu HH:mm:ss 'GMT'")

private def oauthPage (status : Status) (message : String) : Async.Async (Response Body.Any) := do
  -- Lean 4.35's server would add `Date` from the system time-zone files; use fixed UTC rules.
  let now := Time.DateTime.ofTimestamp (← Time.Timestamp.now) Time.TimeZone.ZoneRules.UTC
  let builder := (Response.withStatus status).header! "date" (httpDate.format now)
  let builder := builder.header! "cache-control" "no-store"
  let builder := builder.header! "content-type" "text/html; charset=utf-8"
  let body ← Body.Full.ofString s!"<!doctype html><html lang=\"en\"><meta charset=\"utf-8\"><title>OpenAI sign-in</title><p>{message}</p>"
  return builder.body (Body.Any.ofBody body)

private def startCallback (port : UInt16) (state : String) (result : LoginResult) : IO Server :=
  (Server.serve (.v4 ⟨Net.IPv4Addr.ofParts 127 0 0 1, port⟩) (Server.Handler.ofFn fun req => do
    let target := req.line.uri
    if req.line.method != .get || toString target.path != callbackPath then
      return ← oauthPage .notFound "Callback route not found."
    let query := target.query
    if parameter query "state" != some state then
      return ← oauthPage .badRequest "State mismatch."
    if (parameter query "error").any (! ·.isEmpty) then
      discard <| claim result (.error "OpenAI authorization failed")
      return ← oauthPage .badRequest "OpenAI authorization failed."
    let some code := (parameter query "code").filter (! ·.isEmpty) |
      return ← oauthPage .badRequest "Missing authorization code."
    unless ← claim result (.ok code) do
      return ← oauthPage .conflict "This sign-in has already been handled."
    oauthPage .ok "Signed in to OpenAI. You may now close this page."
    ) { maxConnections := 8, maxRequests := 1 }).block

/-- Sign in using Pi's browser flow. The same prompt accepts a code or the redirected URL. -/
def login (provider : String) : IO Unit := do
  unless ← (← IO.getStdin).isTty do throw (IO.userError "Login requires an interactive terminal")
  let mockPort ← testPort
  let verifier := base64Url (← IO.getRandomBytes 32)
  let codeChallenge ← challenge verifier
  let state := (← IO.getRandomBytes 16).foldl (init := "") fun acc byte =>
    let hex := "0123456789abcdef".toList.toArray
    (acc.push hex[byte.toNat / 16]!).push hex[byte.toNat % 16]!
  let result ← Std.Mutex.new (none : Option (Except String String))
  let manual ← IO.mkRef ""
  let cancelledKey ← Std.Mutex.new false
  let callback ← try
    pure (some (← startCallback (if mockPort.isSome then 0 else callbackPort) state result))
  catch _ => pure none
  try
    let onKey (key : Terminal.Key) : IO Unit := do
      match key with
      | .escape | .control 3 | .control 4 => cancelledKey.atomically (set true)
      | .control 13 | .control 10 =>
        let (code, received) := parseManual (← manual.get)
        let parsed := if received.any (fun value => !value.isEmpty && value != state) then
            .error "State mismatch"
          else match code.filter (! ·.isEmpty) with
            | some code => .ok code
            | none => .error "Missing authorization code"
        discard <| claim result parsed
      | .control 8 | .control 127 => manual.modify fun value => (value.dropEnd 1).toString
      | .char c => manual.modify fun value => if value.utf8ByteSize < 16384 then value.push c else value
      | _ => pure ()
    Terminal.withKeys onKey do
      let url := authorizationUrl (origin mockPort) codeChallenge state
      let stdout ← IO.getStdout
      stdout.putStrLn s!"Open this URL to sign in to OpenAI:\n{url}"
      if mockPort.isSome then
        if let some (.v4 addr) := callback.bind (·.localAddr) then
          stdout.putStrLn s!"Mock callback listening on port {addr.port}"
      stdout.putStrLn "Complete login in your browser, or paste the authorization code / redirect URL and press Enter."
      if callback.isNone then stdout.putStrLn "The callback port is unavailable. Paste the redirect URL here."
      stdout.flush
      if mockPort.isNone then
        try
          let (cmd, args) :=
            if System.Platform.isOSX then
              ("/usr/bin/open", #[url])
            else
              -- xdg-open can wait until the browser closes.
              ("/usr/bin/setsid", #["--fork", "/usr/bin/xdg-open", url])
          let child ← IO.Process.spawn { cmd, args, stdin := .null, stdout := .null, stderr := .null }
          discard child.wait
        catch _ => pure ()
      let cancelled := do
        if (← Terminal.interrupted) || (← cancelledKey.atomically get) then
          throw (IO.userError "Login cancelled")
      repeat
        cancelled
        if let some outcome ← result.atomically get then
          let code ← match outcome with
            | .ok code => pure code
            | .error message => throw (IO.userError message)
          let credential ← requestTokens mockPort [
            ("grant_type", "authorization_code"), ("client_id", clientId), ("code", code),
            ("code_verifier", verifier), ("redirect_uri", redirectUri)
          ] "exchange" cancelled
          Auth.storeOAuth provider credential
          break
        IO.sleep 30
  finally
    if let some callback := callback then callback.shutdownAndWait.block

def logout (provider : String) : IO Unit := do
  let _ ← testPort
  Auth.remove provider

end LeanPi.OAuth
