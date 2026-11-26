import LeanPi.OAuth

open Lean LeanPi

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError s!"Test failed: {label}")

private def credential (token : String) : Auth.OAuthCredentials :=
  { access := "access-" ++ token, refresh := "refresh-" ++ token, expires := 0 }

private def oauthEntry (token : String) : String :=
  "{\"type\": \"oauth\", \"access\": \"access-" ++ token ++ "\", \"refresh\": \"refresh-" ++ token ++
    "\", \"expires\": 0}"

/-- The `refresh` token stored for `provider` in auth.json text, if any. -/
private def storedRefresh (text provider : String) : Option String :=
  match Auth.parseDoc text with
  | .ok json => ((json.getObjValD provider).getObjValAs? String "refresh").toOption
  | .error _ => none

/-- Staging directories left in the agent directory. -/
private def stagingDirs (dir : System.FilePath) : IO (Array System.FilePath) := do
  return (← dir.readDir).filterMap fun entry =>
    if entry.fileName.startsWith ".auth." then some entry.path else none

/--
auth.json write-back fixtures. They run in a child process whose `PI_CODING_AGENT_DIR` is a new
temporary directory (see `main`), and refuse to run anywhere else.
-/
private def authFixtures : IO Unit := do
  let some dir ← IO.getEnv "PI_CODING_AGENT_DIR" | throw (IO.userError "No temporary agent dir")
  unless (dir.splitOn "/leanpi-auth-fixtures.").length == 2 do
    throw (IO.userError "The auth.json fixtures need a temporary agent dir")
  let dir : System.FilePath := ⟨dir⟩
  let path := dir / "auth.json"
  let noRefresh : Auth.OAuthCredentials → IO Unit → IO Auth.OAuthCredentials := fun _ _ =>
    throw (IO.userError "Test failed: refreshed a fresh credential")

  -- A fresh credential is returned and nothing is written.
  let fresh := "{\"p\": " ++ oauthEntry "old" ++ "}"
  IO.FS.writeFile path fresh
  let kept ← Auth.refreshOAuth "p" (pure false) (fun _ => pure false) noRefresh
  check "a fresh credential is returned" (kept.map (·.refresh) == some "refresh-old")
  check "a fresh credential writes nothing" ((← IO.FS.readFile path) == fresh)
  check "a fresh credential stages nothing" (← stagingDirs dir).isEmpty

  -- A refresh keeps a sibling with a lone surrogate and a `-0` byte for byte.
  let siblings := "{\"s\": \"\\ud800\", \"n\": -0, \"p\": "
  IO.FS.writeFile path (siblings ++ oauthEntry "old" ++ "}")
  let rotated ← Auth.refreshOAuth "p" (pure false) (fun _ => pure true)
    (fun _ _ => pure (credential "new"))
  check "a refresh returns the new credential" (rotated.map (·.refresh) == some "refresh-new")
  let text ← IO.FS.readFile path
  check "a refresh keeps the siblings' bytes" (text.startsWith siblings)
  check "a refresh stores the new token" (storedRefresh text "p" == some "refresh-new")
  check "a refresh leaves no staging directory" (← stagingDirs dir).isEmpty

  -- Logging out of the last entry leaves an empty object.
  IO.FS.writeFile path ("{\n  \"p\": " ++ oauthEntry "old" ++ "\n}\n")
  Auth.remove "p"
  let empty := match Auth.parseDoc (← IO.FS.readFile path) with
    | .ok json => json == Json.mkObj []
    | .error _ => false
  check "logging out of the last entry leaves {}" empty

def main (args : List String) : IO Unit := do
  if args == ["auth-fixtures"] then
    authFixtures
    return
  for (verifier, expected) in #[
    ("dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
      "E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM"),
    ("abc", "ungWv48Bz-pBQUDeXa4iI7ADYaOWF3qctBD_YfIAFa0")
  ] do
    unless (← LeanPi.OAuth.challenge verifier) == expected do
      throw (IO.userError "PKCE challenge did not match the test vector")
  IO.println "PKCE S256 vectors passed"
  -- Run the auth.json fixtures in a child whose agent directory is a new temporary directory.
  let made ← IO.Process.output {
    cmd := "/usr/bin/mktemp", args := #["-d", "/tmp/leanpi-auth-fixtures.XXXXXXXX"] }
  unless made.exitCode == 0 do throw (IO.userError "Could not make a temporary agent dir")
  let dir := made.stdout.trimAscii.toString
  let child ← IO.Process.output {
    cmd := (← IO.appPath).toString, args := #["auth-fixtures"],
    env := #[("PI_CODING_AGENT_DIR", some dir)] }
  IO.FS.removeDirAll dir
  unless child.exitCode == 0 do
    throw (IO.userError s!"auth.json fixtures failed:\n{child.stdout}{child.stderr}")
  IO.println "auth.json fixtures passed"
