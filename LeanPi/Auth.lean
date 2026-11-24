import Lean.Data.Json
import Std.Time.DateTime.Timestamp
import LeanPi.Compat.Json

namespace LeanPi.Auth
open Lean

structure OAuthCredentials where
  access : String
  refresh : String
  expires : Nat
  accountId : Option String := none
  deriving FromJson

inductive Credential where
  | apiKey (key : Option String)
  | oauth (credential : OAuthCredentials)

def agentDir : IO System.FilePath := do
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
    let .ok (credential : OAuthCredentials) := fromJson? value | throw invalid
    if credential.access.isEmpty || credential.refresh.isEmpty then throw invalid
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

private def readDocument (path : System.FilePath) : IO (String × Json) := do
  let content ← try IO.FS.readFile path catch
    | _ => throw (IO.userError "Could not read auth.json")
  let text := if content.startsWith (String.singleton (Char.ofNat 0xfeff)) then
    (content.drop 1).toString else content
  let .ok json := Compat.Json.parse text | throw (IO.userError "Invalid auth.json")
  unless json.getObj?.isOk do throw (IO.userError "Invalid auth.json")
  return (content, json)

private def readEntries (path : System.FilePath) : IO Json :=
  Prod.snd <$> readDocument path

open Std.Internal.Parsec Std.Internal.Parsec.String in
-- Use Lean's JSON parser for offsets so other entries keep their original bytes.
private def editEntry (content provider : String) : IO (Option Json → String) := do
  let position : Parser String.Pos.Raw := fun it => .success it it.2.offset
  let locate := do
    if (← peek!) == Char.ofNat 0xfeff then skip
    ws
    skipChar '{'
    ws
    let first ← position
    let mut comma := none
    while (← peek!) != '}' do
      let keyStart ← position
      skipChar '"'
      let key ← Json.Parser.str
      ws
      skipChar ':'
      ws
      let valueStart ← position
      discard Compat.Json.Parser.anyCore
      let separator ← position
      if key == provider then
        let followingComma := (← peek!) == ','
        let removeStart := comma.getD keyStart
        let removeEnd ← if comma.isNone && followingComma then skip *> position else pure separator
        let original := content.extract (content.pos! valueStart) (content.pos! separator)
        let valueEnd : String.Pos.Raw := ⟨valueStart.byteIdx + original.trimAsciiEnd.toString.utf8ByteSize⟩
        return fun value => match value with
          | some json => (content.extract content.startPos (content.pos! valueStart)) ++
            json.compress ++ (content.sliceFrom (content.pos! valueEnd)).copy
          | none => (content.extract content.startPos (content.pos! removeStart)) ++
            (content.sliceFrom (content.pos! removeEnd)).copy
      if (← peek!) == ',' then
        comma := some separator
        skip
        ws
    let closing ← position
    return fun value => match value with
      | none => content
      | some json => (content.extract content.startPos (content.pos! closing)) ++
        (if closing == first then "" else ", ") ++
        (toJson provider).compress ++ ": " ++ json.compress ++ (content.sliceFrom (content.pos! closing)).copy
  let .ok edit := Parser.run locate content | throw (IO.userError "Invalid auth.json")
  return edit

private def credentialAt (entries : Json) (provider : String) : IO (Option Credential) :=
  (entries.getObjVal? provider).toOption.mapM decode

def nowMs : IO Nat :=
  return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

private def modified (lock : System.FilePath) : IO (Option IO.FS.SystemTime) := do
  try return some (← lock.metadata).modified catch
    | .noFileOrDirectory .. => return none
    | _ => throw (IO.userError "Could not inspect auth.json lock")

private def runQuiet (cmd : String) (args : Array String) : IO Unit := do
  let child ← IO.Process.spawn { cmd, args, stdin := .null, stdout := .null, stderr := .null }
  unless (← child.wait) == 0 do throw (IO.userError "Could not update auth.json storage")

private def acquire (lock : System.FilePath) (cancelled : BaseIO Bool) : IO Unit := do
  let deadline := (← IO.monoMsNow) + 30000
  let mut delay := 10
  while true do
    if ← cancelled then throw (IO.userError "Request aborted")
    try
      IO.FS.createDir lock
      return
    catch
      | .alreadyExists .. => pure ()
      | _ => throw (IO.userError "Could not acquire auth.json lock")
    if let some time ← modified lock then
      let mtime := time.sec * 1000 + Int.ofNat (time.nsec.toNat / 1000000)
      if mtime + 30000 < Int.ofNat (← nowMs) && (← modified lock) == some time then
        try IO.FS.removeDir lock catch
          | .noFileOrDirectory .. => pure ()
          | _ => throw (IO.userError "Could not remove stale auth.json lock")
        continue
    if (← IO.monoMsNow) >= deadline then throw (IO.userError "Timed out waiting for auth.json lock")
    IO.sleep delay.toUInt32
    delay := min (delay * 2) 1000

/-- Pi uses proper-lockfile's directory beside the canonical auth file. Refresh polls the
lease during HTTP and renews before Pi's synchronous readers can consider it stale. -/
private def withLock (path : System.FilePath) (cancelled : BaseIO Bool)
    (action : IO Unit → IO α) : IO α := do
  let lock : System.FilePath := ⟨path.toString ++ ".lock"⟩
  acquire lock cancelled
  let mtime ← IO.mkRef (← modified lock)
  let lastRenewed ← IO.mkRef (← IO.monoMsNow)
  let verify := do
    let time ← mtime.get
    unless time.isSome && (← modified lock) == time do
      throw (IO.userError "Lost auth.json lock")
  let renew := do
    verify
    let now ← IO.monoMsNow
    if now - (← lastRenewed.get) >= 2000 then
      runQuiet "/usr/bin/touch" #["-cm", lock.toString]
      mtime.set (← modified lock)
      lastRenewed.set now
  try
    if ← cancelled then throw (IO.userError "Request aborted")
    renew
    action renew
  finally
    try
      if (← mtime.get).isSome && (← modified lock) == (← mtime.get) then
        IO.FS.removeDir lock
    catch _ => pure ()

/-- Read one provider credential. Errors omit file contents and provider-supplied values. -/
def read (provider : String) : IO (Option Credential) := do
  let path := (← agentDir) / "auth.json"
  unless ← path.pathExists do return none
  credentialAt (← readEntries path) provider

/-- Match Pi's locking reader so a concurrent Pi writer cannot expose a partial JSON file. -/
def readLocked (provider : String) (cancelled : BaseIO Bool) : IO (Option Credential) := do
  let path := (← agentDir) / "auth.json"
  unless ← path.pathExists do return none
  let path ← IO.FS.realPath path
  withLock path cancelled fun _ => do
    credentialAt (← readEntries path) provider

private def withStagingFile (parent : System.FilePath)
    (action : System.FilePath → BaseIO Unit → IO α) : IO α := do
  let out ← IO.Process.output {
    cmd := "/usr/bin/mktemp", args := #["-d", (parent / ".auth.XXXXXXXX").toString] }
  unless out.exitCode == 0 do throw (IO.userError "Could not stage auth.json")
  let dir : System.FilePath := ⟨out.stdout.trimAscii.toString⟩
  let stage := dir / "auth.json"
  let retain ← IO.mkRef false
  try
    runQuiet "/bin/chmod" #["-N", dir.toString]
    action stage (retain.set true)
  finally
    unless ← retain.get do
      try IO.FS.removeFile stage catch
        | .noFileOrDirectory .. => pure ()
        | _ => throw (IO.userError "Could not remove staged auth.json")
      IO.FS.removeDir dir

private def ensureAuthFile : IO System.FilePath := do
  let dir ← agentDir
  let dir ← if dir.isAbsolute then pure dir else pure ((← IO.currentDir) / dir)
  unless ← dir.isDir do runQuiet "/bin/mkdir" #["-m", "700", "-p", dir.toString]
  let dir ← IO.FS.realPath dir
  let path := dir / "auth.json"
  unless ← path.pathExists do
    withStagingFile dir fun stage _ => do
      IO.FS.writeFile stage "{}"
      IO.setAccessRights stage { user := { read := true, write := true } }
      try IO.FS.hardLink stage path catch
        | .alreadyExists .. => pure ()
        | _ => throw (IO.userError "Could not create auth.json")
  IO.FS.realPath path

private def writeEntries (path : System.FilePath) (renew : IO Unit) (next : IO (String × α))
    (keep : Bool := true) : IO α := do
  let some parent := path.parent | throw (IO.userError "Invalid auth.json path")
  withStagingFile parent fun stage retain => do
    -- Preserve existing mode and ACLs inside the private staging directory.
    runQuiet "/bin/cp" #["-p", path.toString, stage.toString]
    let h ← IO.FS.Handle.mk stage .write
    let (entries, result) ← next
    h.putStr entries
    h.flush
    try
      renew
      IO.FS.rename stage path
    catch _ =>
      -- Logout acquired nothing new, so a retry is safe and no snapshot is kept.
      unless keep do throw (IO.userError "Could not install auth.json")
      -- A refresh may have invalidated the only token in the installed file.
      retain
      try
        IO.setAccessRights stage { user := { read := true, write := true } }
        runQuiet "/bin/chmod" #["-N", stage.toString]
      catch _ =>
        throw (IO.userError s!"Could not install auth.json or set recovery file permissions. Recovery file is in a private directory at {stage}")
      throw (IO.userError s!"Could not install auth.json. Recovery file retained at {stage}")
    return result

private def oauthFields (credential : OAuthCredentials) : List (String × Json) := [
  ("type", toJson "oauth"), ("access", toJson credential.access),
  ("refresh", toJson credential.refresh), ("expires", toJson credential.expires),
  ("accountId", toJson credential.accountId)]

def storeOAuth (provider : String) (credential : OAuthCredentials) : IO Unit := do
  let path ← ensureAuthFile
  withLock path (pure false) fun renew => do
    let (content, _) ← readDocument path
    let edit ← editEntry content provider
    writeEntries path renew (pure (edit (some (Json.mkObj (oauthFields credential))), ()))

def remove (provider : String) : IO Unit := do
  let path := (← agentDir) / "auth.json"
  let path ← try
    discard path.metadata
    IO.FS.realPath path
  catch
    | .noFileOrDirectory .. => return
    | e => throw e
  withLock path (pure false) fun renew => do
    let (content, entries) ← readDocument path
    let .ok members := entries.getObj? | throw (IO.userError "Invalid auth.json")
    if members.contains provider then
      let edit ← editEntry content provider
      writeEntries path renew (pure (edit none, ())) (keep := false)

/-- Recheck the current credential inside the lock before rotating its refresh token. -/
def refreshOAuth (provider : String) (cancelled : BaseIO Bool)
    (needed : OAuthCredentials → IO Bool)
    (refresh : OAuthCredentials → IO Unit → IO OAuthCredentials) : IO (Option OAuthCredentials) := do
  let path := (← agentDir) / "auth.json"
  unless ← path.pathExists do return none
  let path ← IO.FS.realPath path
  withLock path cancelled fun renew => do
    let (content, entries) ← readDocument path
    let some (.oauth current) ← credentialAt entries provider | return none
    unless ← needed current do return some current
    if ← cancelled then throw (IO.userError "Request aborted")
    let edit ← editEntry content provider
    writeEntries path renew do
      let updated ← refresh current renew
      let original := entries.getObjValD provider
      let merged := (oauthFields updated).foldl
        (fun json (key, value) => json.setObjVal! key value) original
      pure (edit (some merged), some updated)

end LeanPi.Auth
