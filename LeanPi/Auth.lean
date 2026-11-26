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

/-- Parse auth.json text: drop a byte order mark, parse, and require an object. -/
def parseDoc (text : String) : Except String Json := do
  let text := if text.startsWith (String.singleton (Char.ofNat 0xfeff)) then
    (text.drop 1).toString else text
  let json ← Compat.Json.parse text
  unless json.getObj?.isOk do throw "auth.json is not a JSON object"
  return json

private def readDocument (path : System.FilePath) : IO (String × Json) := do
  let content ← try IO.FS.readFile path catch
    | _ => throw (IO.userError "Could not read auth.json")
  let .ok json := parseDoc content | throw (IO.userError "Invalid auth.json")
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

open Std.Internal.Parsec Std.Internal.Parsec.String in
/--
For each member of the JSON object `text`, in order: the decoded key, the raw key text (quotes
included) and the raw value text. `none` unless `text` is one JSON object, with an optional byte
order mark. It reads members with the same parser steps as `editEntry`.
-/
def rawMembers (text : String) : Option (List (String × String × String)) :=
  let position : Parser String.Pos.Raw := fun it => .success it it.2.offset
  let slice (start stop : String.Pos.Raw) : String := text.extract (text.pos! start) (text.pos! stop)
  let scan : Parser (Array (String × String × String)) := do
    if (← peek!) == Char.ofNat 0xfeff then skip
    ws
    skipChar '{'
    ws
    let mut members := #[]
    if (← peek!) != '}' then
      repeat
        let keyStart ← position
        skipChar '"'
        let key ← Json.Parser.str
        let keyEnd ← position
        ws
        skipChar ':'
        ws
        let valueStart ← position
        discard Compat.Json.Parser.anyCore
        let valueEnd ← position
        -- `anyCore` also reads the whitespace after the value, which no JSON value ends with.
        members := members.push
          (key, slice keyStart keyEnd, (slice valueStart valueEnd).trimAsciiEnd.toString)
        if (← peek!) != ',' then break
        skip
        ws
    skipChar '}'
    ws
    eof
    return members
  match Parser.run scan text with
  | .ok members => some members.toList
  | .error _ => none

/-- The raw key and raw value text of the first member whose decoded key is `key`. -/
def rawLookup (members : List (String × String × String)) (key : String) :
    Option (String × String) :=
  (members.find? (·.1 == key)).map (·.2)

private theorem rawLookup_of_not_mem {members : List (String × String × String)} {key : String}
    (h : key ∉ members.map (·.1)) : rawLookup members key = none := by
  unfold rawLookup
  simp only [Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  intro member hmember hkey
  exact h (List.mem_map.mpr ⟨member, hmember, hkey⟩)

/-- Checking the keys of both texts is enough: any other key is absent from both. -/
theorem siblings_of_check {a b : List (String × String × String)} {provider : String}
    (h : (a.map (·.1) ++ b.map (·.1)).all
      (fun q => q == provider || decide (rawLookup b q = rawLookup a q)) = true) :
    ∀ q, q ≠ provider → rawLookup b q = rawLookup a q := by
  intro q hq
  by_cases hm : q ∈ a.map (·.1) ++ b.map (·.1)
  · have := List.all_eq_true.mp h q hm
    simpa [hq] using this
  · simp only [List.mem_append, not_or] at hm
    rw [rawLookup_of_not_mem hm.1, rawLookup_of_not_mem hm.2]

/--
A text that may replace `locked`, the auth.json text read under the lock. It parses as an object,
every entry other than `provider` keeps its raw key and raw value text, and `provider`'s raw value
is `value` compressed, or absent when `value` is `none`. `provider` is ASCII, so matching it by
decoded key is exact. Only `checkSplice` makes one; the constructor audit in the root module
checks that.
-/
structure CheckedSplice (locked provider : String) (value : Option Json) where private mk ::
  text : String
  ascii : provider.all (fun (c : Char) => decide (c.toNat < 128)) = true
  valid : (parseDoc text).isOk = true
  frame : ∃ a b, rawMembers locked = some a ∧ rawMembers text = some b ∧
    (∀ q, q ≠ provider → rawLookup b q = rawLookup a q) ∧
    (rawLookup b provider).map (·.2) = value.map Json.compress

/-- Check `text`, a candidate to replace `locked`, against the frame that `CheckedSplice` states. -/
def checkSplice (locked provider : String) (value : Option Json) (text : String) :
    Option (CheckedSplice locked provider value) :=
  if ascii : provider.all (fun (c : Char) => decide (c.toNat < 128)) = true then
    if valid : (parseDoc text).isOk = true then
      match ha : rawMembers locked, hb : rawMembers text with
      | some a, some b =>
        if siblings : (a.map (·.1) ++ b.map (·.1)).all
            (fun q => q == provider || decide (rawLookup b q = rawLookup a q)) = true then
          if target : (rawLookup b provider).map (·.2) = value.map Json.compress then
            some (CheckedSplice.mk text ascii valid
              ⟨a, b, ha, hb, siblings_of_check siblings, target⟩)
          else none
        else none
      | _, _ => none
    else none
  else none

private def accepts (locked provider : String) (value : Option Json) (text : String) : Bool :=
  (checkSplice locked provider value text).isSome

-- Only the target entry may change. Texts that Lean's parser reads as equal but Pi tells apart,
-- such as `-0` and `0`, or a lone surrogate and U+FFFD, count as changes.
#guard accepts "{\"a\": -0, \"p\": 1}" "p" (some (toJson (2 : Nat))) "{\"a\": -0, \"p\": 2}"
#guard !accepts "{\"a\": -0, \"p\": 1}" "p" (some (toJson (2 : Nat))) "{\"a\": 0, \"p\": 2}"
#guard !accepts "{\"a\": \"\\ufffd\", \"p\": 1}" "p" (some (toJson (2 : Nat)))
  "{\"a\": \"\\ud800\", \"p\": 2}"
#guard !accepts "{\"\\ufffd\": 1, \"p\": 1}" "p" (some (toJson (2 : Nat)))
  "{\"\\ud800\": 1, \"p\": 2}"
#guard !accepts "{\"a\": [1,2], \"p\": 1}" "p" (some (toJson (2 : Nat))) "{\"a\": [1, 2], \"p\": 2}"
#guard !accepts "{\"a\": 1, \"p\": 1}" "p" (some (toJson (2 : Nat))) "{\"a\": 1, \"p\": 2, \"b\": 3}"
#guard !accepts "{\"a\": 1, \"b\": 3, \"p\": 1}" "p" (some (toJson (2 : Nat))) "{\"a\": 1, \"p\": 2}"
-- The target must hold exactly the new value: dropped, unchanged or reformatted fails.
#guard !accepts "{\"a\": 1, \"p\": 1}" "p" (some (toJson (2 : Nat))) "{\"a\": 1}"
#guard !accepts "{\"a\": 1, \"p\": 1}" "p" (some (toJson (2 : Nat))) "{\"a\": 1, \"p\": 1}"
#guard !accepts "{\"a\": 1, \"p\": 1}" "p" (some (toJson [(2 : Nat)])) "{\"a\": 1, \"p\": [ 2 ]}"
#guard !accepts "{\"a\": 1, \"p\": 1}" "p" none "{\"a\": 1, \"p\": 1}"
-- The candidate must be one JSON object.
#guard !accepts "{\"a\": 1, \"p\": 1}" "p" (some (toJson (2 : Nat))) "{\"a\": 1, \"p\": 2} x"
#guard !accepts "{\"a\": 1, \"p\": 1}" "p" (some (toJson (2 : Nat))) "{\"a\": 1, \"p\": 2, \"p\": 2}"
-- A provider that is not ASCII is refused: here the key `"\ud800"` decodes to U+FFFD, so
-- without the check it would be taken for the provider `"\uFFFD"`.
#guard !accepts "{\"\\ud800\": 1}" "\uFFFD" none "{}"

/-- `editEntry`'s own output for `value` passes `checkSplice` against `locked`. -/
private def editChecks (locked provider : String) (value : Option Json) : IO Bool := do
  return accepts locked provider value ((← editEntry locked provider) value)

#eval show IO Unit from do
  let new := Json.mkObj [("type", "oauth"), ("refresh", "new")]
  -- Setting and removing an entry, beside a sibling with a lone surrogate.
  let surrogate := "{\"s\": \"\\ud800\", \"p\": {\"type\": \"oauth\", \"refresh\": \"old\"}}"
  unless ← editChecks surrogate "p" (some new) do throw (IO.userError "set beside a surrogate")
  unless ← editChecks surrogate "p" none do throw (IO.userError "remove beside a surrogate")
  -- Adding an entry, with a byte order mark and pretty printing.
  unless ← editChecks "\uFEFF{\n  \"a\": 1\n}\n" "p" (some new) do throw (IO.userError "add")
  unless ← editChecks "{}" "p" (some new) do throw (IO.userError "add to empty")
  -- Removing the last entry leaves an empty object.
  let last := "{\n  \"p\": {\"refresh\": \"old\"}\n}\n"
  unless ← editChecks last "p" none do throw (IO.userError "remove the last entry")
  let .ok empty := parseDoc ((← editEntry last "p") none) | throw (IO.userError "parse")
  unless empty == Json.mkObj [] do throw (IO.userError "the last entry left a non-empty object")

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

/-- The change a write makes to the target provider's entry. -/
inductive Change where
  /-- Set the entry to this value. -/
  | set (value : Json)
  /-- Remove the entry. -/
  | remove

/-- What `writeEntries` does after reading auth.json under the lock. -/
inductive Plan (α : Type) where
  /-- Return this result and write nothing. -/
  | unchanged (result : α)
  /-- Run this effect, which may refresh a token, then write its change. -/
  | change (effect : IO (Change × α))

/-- Keep `stage` as a recovery file that only the user can read, then fail with `message`, or with
`privateMessage` if its permissions could not be set. -/
private def retainRecovery (stage : System.FilePath) (retain : BaseIO Unit)
    (message privateMessage : String) : IO α := do
  retain
  try
    IO.setAccessRights stage { user := { read := true, write := true } }
    runQuiet "/bin/chmod" #["-N", stage.toString]
  catch _ => throw (IO.userError privateMessage)
  throw (IO.userError message)

/--
Change `provider`'s entry in auth.json, inside the caller's lock, in this order:
1. read auth.json;
2. ask `plan` what to do; `.unchanged` returns at once and writes nothing;
3. locate the entry with `splice`, which may throw, before any effect;
4. stage a copy of auth.json;
5. run the effect, which may refresh a token;
6. splice the new value in and check the text with `checkSplice`;
7. install the checked text.

If the check fails, auth.json is left as it is. Login and refresh (`keep`) then keep the new value
alone in a recovery file, built without `splice`; logout keeps nothing.
-/
private def writeEntries (path : System.FilePath) (renew : IO Unit) (provider : String)
    (plan : Json → IO (Plan α)) (splice : String → String → IO (Option Json → String) := editEntry)
    (keep : Bool := true) : IO α := do
  let (content, old) ← readDocument path
  match ← plan old with
  | .unchanged result => return result
  | .change effect =>
    let edit ← splice content provider
    let some parent := path.parent | throw (IO.userError "Invalid auth.json path")
    withStagingFile parent fun stage retain => do
      -- Preserve existing mode and ACLs inside the private staging directory.
      runQuiet "/bin/cp" #["-p", path.toString, stage.toString]
      let h ← IO.FS.Handle.mk stage .write
      let (change, result) ← effect
      let value := match change with
        | .set value => some value
        | .remove => none
      let some checked := checkSplice content provider value (edit value) | do
        let rejected := "the edited text failed its check, so auth.json was not changed"
        let some value := value.filter fun _ => keep |
          throw (IO.userError s!"Could not update auth.json: {rejected}")
        -- Built without the splicer, so a faulty splice cannot lose a new or rotated token.
        h.putStr (Json.mkObj [(provider, value)]).compress
        h.flush
        retainRecovery stage retain
          s!"Could not update auth.json: {rejected}. Recovery file with only the {provider} entry retained at {stage}"
          s!"Could not update auth.json: {rejected}, and the recovery file permissions could not be set. Recovery file with only the {provider} entry is in a private directory at {stage}"
      h.putStr checked.text
      h.flush
      try
        renew
        IO.FS.rename stage path
      catch _ =>
        -- Logout acquired nothing new, so a retry is safe and no snapshot is kept.
        unless keep do throw (IO.userError "Could not install auth.json")
        -- A refresh may have invalidated the only token in the installed file.
        retainRecovery stage retain s!"Could not install auth.json. Recovery file retained at {stage}"
          s!"Could not install auth.json or set recovery file permissions. Recovery file is in a private directory at {stage}"
      return result

private def oauthFields (credential : OAuthCredentials) : List (String × Json) := [
  ("type", toJson "oauth"), ("access", toJson credential.access),
  ("refresh", toJson credential.refresh), ("expires", toJson credential.expires),
  ("accountId", toJson credential.accountId)]

/-- Store a new OAuth credential. `splice` is a test seam; its output still has to pass
`checkSplice`. -/
def storeOAuth (provider : String) (credential : OAuthCredentials)
    (splice : String → String → IO (Option Json → String) := editEntry) : IO Unit := do
  let path ← ensureAuthFile
  withLock path (pure false) fun renew =>
    writeEntries path renew provider (splice := splice) fun _ =>
      pure (.change (pure (.set (Json.mkObj (oauthFields credential)), ())))

def remove (provider : String) : IO Unit := do
  let path := (← agentDir) / "auth.json"
  let path ← try
    discard path.metadata
    IO.FS.realPath path
  catch
    | .noFileOrDirectory .. => return
    | e => throw e
  withLock path (pure false) fun renew =>
    writeEntries path renew provider (keep := false) fun entries => do
      let .ok members := entries.getObj? | throw (IO.userError "Invalid auth.json")
      return if members.contains provider then .change (pure (.remove, ())) else .unchanged ()

/-- Recheck the current credential inside the lock before rotating its refresh token. `splice`
is a test seam; its output still has to pass `checkSplice`. -/
def refreshOAuth (provider : String) (cancelled : BaseIO Bool)
    (needed : OAuthCredentials → IO Bool)
    (refresh : OAuthCredentials → IO Unit → IO OAuthCredentials)
    (splice : String → String → IO (Option Json → String) := editEntry) :
    IO (Option OAuthCredentials) := do
  let path := (← agentDir) / "auth.json"
  unless ← path.pathExists do return none
  let path ← IO.FS.realPath path
  withLock path cancelled fun renew =>
    writeEntries path renew provider (splice := splice) fun entries => do
      let some (.oauth current) ← credentialAt entries provider | return .unchanged none
      unless ← needed current do return .unchanged (some current)
      if ← cancelled then throw (IO.userError "Request aborted")
      return .change do
        let updated ← refresh current renew
        let original := entries.getObjValD provider
        let merged := (oauthFields updated).foldl
          (fun json (key, value) => json.setObjVal! key value) original
        return (.set merged, some updated)

end LeanPi.Auth
