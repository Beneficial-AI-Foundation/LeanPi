import CODE.LeanPi.OAuth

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
  if ← path.pathExists then throw (IO.userError "The auth.json fixtures need an agent dir without auth.json")
  let noRefresh : Auth.OAuthCredentials → IO Unit → IO Auth.OAuthCredentials := fun _ _ =>
    throw (IO.userError "Test failed: refreshed a fresh credential")

  -- A fresh credential is returned and nothing is written.
  let fresh := "{\"p\": " ++ oauthEntry "old" ++ "}"
  IO.FS.writeFile path fresh
  let kept ← Auth.refreshOAuth "p" (pure false) (fun _ => pure false) noRefresh
  check "a fresh credential is returned" (kept.map (·.refresh) == some "refresh-old")
  check "a fresh credential writes nothing" ((← IO.FS.readFile path) == fresh)
  check "a fresh credential stages nothing" (← stagingDirs dir).isEmpty

  -- The callback catches a lost lease and returns a credential. The commit must still fail.
  let caught ← IO.mkRef false
  let rejected ← (Auth.refreshOAuth "p" (pure false) (fun _ => pure true) fun _ renew => do
    IO.FS.removeDir (dir / "auth.json.lock")
    try renew catch e => caught.set (toString e == "Lost auth.json lock")
    return credential "uninstalled").toBaseIO
  check "refresh caught the lost lock" (← caught.get)
  check "commit rejected the returned credential" (!rejected.isOk)
  check "failed commit kept auth.json unchanged" ((← IO.FS.readFile path) == fresh)
  let recovery ← stagingDirs dir
  check "failed commit retained the staged credential" (recovery.size == 1)
  for stage in recovery do
    check "recovery holds the returned credential"
      (storedRefresh (← IO.FS.readFile (stage / "auth.json")) "p" == some "refresh-uninstalled")
    IO.FS.removeDirAll stage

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

  -- A fresh credential never reaches the splicer.
  IO.FS.writeFile path fresh
  let never : String → String → IO (Option Json → String) := fun _ _ =>
    throw (IO.userError "Test failed: the splicer ran for a fresh credential")
  discard <| Auth.refreshOAuth "p" (pure false) (fun _ => pure false) noRefresh never

  -- A faulty splicer is rejected for login and refresh. auth.json keeps its bytes, and the
  -- recovery file holds only the new entry.
  let splicedAs (sibling : String) : String → String → IO (Option Json → String) := fun _ _ =>
    pure fun value => "{" ++ sibling ++ ", \"p\": " ++ (value.getD .null).compress ++ "}"
  let faulty : List (String × String × (String → String → IO (Option Json → String))) := [
    ("a sibling's -0 becomes 0", "\"n\": -0", splicedAs "\"n\": 0"),
    ("a sibling value's U+FFFD becomes a lone surrogate", "\"s\": \"\\ufffd\"",
      splicedAs "\"s\": \"\\ud800\""),
    ("a sibling key's U+FFFD becomes a lone surrogate", "\"\\ufffd\": 1",
      splicedAs "\"\\ud800\": 1"),
    ("the new token is dropped", "\"n\": 1", fun content _ => pure fun _ => content)]
  for (label, sibling, splice) in faulty do
    for operation in ["login", "refresh"] do
      let before := "{" ++ sibling ++ ", \"p\": " ++ oauthEntry "old" ++ "}"
      IO.FS.writeFile path before
      let result ← (if operation == "login" then Auth.storeOAuth "p" (credential "new") splice
        else discard <| Auth.refreshOAuth "p" (pure false) (fun _ => pure true)
          (fun _ _ => pure (credential "new")) splice).toBaseIO
      let case := s!"{operation} when {label}"
      let message := match result with
        | .ok _ => ""
        | .error error => toString error
      check s!"{case}: fails" result.isOk.not
      check s!"{case}: says the recovery file holds only the entry"
        ((message.splitOn "Recovery file with only the p entry").length == 2)
      check s!"{case}: auth.json keeps its bytes" ((← IO.FS.readFile path) == before)
      let stages ← stagingDirs dir
      check s!"{case}: one recovery file" (stages.size == 1)
      for stage in stages do
        let recovery ← IO.FS.readFile (stage / "auth.json")
        check s!"{case}: the recovery file holds the new token"
          (storedRefresh recovery "p" == some "refresh-new")
        let only := match Auth.parseDoc recovery with
          | .ok json => (json.getObj?.toOption.map (·.size)) == some 1
          | .error _ => false
        check s!"{case}: the recovery file holds only that entry" only
        IO.FS.removeDirAll stage

  -- A provider name that is not ASCII is refused, so the key "\ud800", which decodes to
  -- U+FFFD, cannot be removed as provider "\uFFFD". Logout writes nothing.
  let surrogateKey := "{\"\\ud800\": 1}"
  IO.FS.writeFile path surrogateKey
  let removed ← (Auth.remove "\uFFFD").toBaseIO
  check "a non-ASCII provider's logout fails" removed.isOk.not
  check "a non-ASCII provider's logout writes nothing" ((← IO.FS.readFile path) == surrogateKey)
  check "a rejected logout keeps no recovery file" (← stagingDirs dir).isEmpty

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
