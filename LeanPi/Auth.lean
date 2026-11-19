import Lean.Data.Json

namespace LeanPi.Auth
open Lean

structure OAuthCredentials where
  access : String
  refresh : String
  expires : Nat
  deriving FromJson

inductive Credential where
  | apiKey (key : Option String)
  | oauth (credential : OAuthCredentials)

private def agentDir : IO System.FilePath := do
  let dir := (← IO.getEnv "PI_CODING_AGENT_DIR").getD ""
  if !dir.isEmpty && dir != "~" && !dir.startsWith "~/" then return ⟨dir⟩
  let some home ← IO.getEnv "HOME" | throw (IO.userError "Could not locate the Pi agent directory")
  let home : System.FilePath := ⟨home⟩
  if dir.isEmpty then return home / ".pi" / "agent"
  if dir == "~" then return home
  return home / (dir.drop 2).toString

private def nameStart (c : Char) : Bool :=
  c.toNat < 128 && (c.isAlpha || c == '_')

private def nameChar (c : Char) : Bool :=
  nameStart c || c.isDigit

private def envValue (env : Json) (name : List Char) : IO (Option String) := do
  let name := String.ofList name
  if let .ok value := env.getObjValAs? String name then
    if !value.isEmpty then return some value
  return (← IO.getEnv name).filter (! ·.isEmpty)

private partial def expandKey (env : Json) (chars : List Char) (result : String) :
    IO (Option String) := do
  match chars with
  | [] => return some result
  | '$' :: '$' :: rest => expandKey env rest (result.push '$')
  | '$' :: '!' :: rest => expandKey env rest (result.push '!')
  | '$' :: '{' :: rest =>
    let name := rest.takeWhile (· != '}')
    match name, rest.drop name.length with
    | first :: tail, '}' :: after =>
      if nameStart first && tail.all nameChar then
        let some value ← envValue env name | return none
        return ← expandKey env after (result ++ value)
    | _, _ => pure ()
    expandKey env ('{' :: rest) (result.push '$')
  | '$' :: first :: rest =>
    if nameStart first then
      let name := rest.takeWhile nameChar
      let some value ← envValue env (first :: name) | return none
      expandKey env (rest.drop name.length) (result ++ value)
    else expandKey env (first :: rest) (result.push '$')
  | first :: rest => expandKey env rest (result.push first)

def resolveConfigValue (value : String) : IO (Option String) :=
  if value.startsWith "!" then pure none else expandKey .null value.toList ""

private def decode (value : Json) : IO Credential := do
  let invalid := IO.userError "Invalid credential in auth.json"
  match value.getObjValAs? String "type" with
  | .ok "oauth" =>
    let .ok credential := fromJson? value | throw invalid
    return .oauth credential
  | .ok "api_key" =>
    let env := (value.getObjVal? "env").toOption.getD (Json.mkObj [])
    let .ok entries := env.getObj? | throw invalid
    unless entries.toList.all (fun (_, v) => v.getStr?.isOk) do throw invalid
    let .ok key := value.getObjVal? "key" | return .apiKey none
    let .ok key := key.getStr? | throw invalid
    -- shortcut: command-valued keys are unsupported until credential commands have an explicit opt-in.
    if key.startsWith "!" then throw (IO.userError "Command-valued API key is unsupported")
    return .apiKey (← expandKey env key.toList "")
  | _ => throw invalid

/-- Read one provider credential. Errors omit the file contents, paths and provider-supplied values. -/
def read (provider : String) : IO (Option Credential) := do
  let path := (← agentDir) / "auth.json"
  let content ← try IO.FS.readFile path catch
    | .noFileOrDirectory .. => return none
    | _ => throw (IO.userError "Could not read auth.json")
  let content := if content.startsWith (String.singleton (Char.ofNat 0xfeff)) then
    (content.drop 1).toString else content
  let .ok json := Json.parse content | throw (IO.userError "Invalid auth.json")
  let .ok entries := json.getObj? | throw (IO.userError "Invalid auth.json")
  let some value := entries.get? provider | return none
  return some (← decode value)

end LeanPi.Auth
