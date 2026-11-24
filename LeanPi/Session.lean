import LeanPi.Types
import LeanPi.Tools.Files
import Std.Time.Format
import Std.Data.HashMap
import LeanPi.Compat.Json

namespace LeanPi.Session
open Lean System Std.Time

private def get (value : Json) (key : String) : Json :=
  (value.getObjVal? key).toOption.getD .null

private def str (value : Json) (key : String) : String :=
  (value.getObjValAs? String key).toOption.getD ""

private def timestampFormat : GenericFormat .any := datespec("uuuu-MM-dd'T'HH:mm:ss.SSSXXX")

private def isoTime : IO String := do
  let date := Std.Time.DateTime.ofTimestampWithZone (← Std.Time.Timestamp.now) .UTC
  return timestampFormat.format date

private def hex (bytes : ByteArray) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (bytes.data.toList.flatMap fun byte =>
    [digits[byte.toNat / 16]!, digits[byte.toNat % 16]!])

def uuid : IO String := do
  let bytes ← IO.getRandomBytes 16
  let data := (bytes.data.set! 6 ((bytes[6]! &&& 15) ||| 64)).set! 8 ((bytes[8]! &&& 63) ||| 128)
  let x := hex ⟨data⟩
  return String.intercalate "-" ([(0, 8), (8, 4), (12, 4), (16, 4), (20, 12)].map fun (i, n) =>
    ((x.drop i).take n).toString)

def directory (agentDir cwd : FilePath) : FilePath :=
  let path := cwd.toString
  let path := if path.startsWith "/" || path.startsWith "\\" then (path.drop 1).toString else path
  agentDir / "sessions" / ("--" ++ String.ofList (path.toList.map fun c =>
    if c == '/' || c == '\\' || c == ':' then '-' else c) ++ "--")

structure State where
  path : Option FilePath
  header : Json
  entries : Array Json := #[]
  private byId : Std.HashMap String Json := {}
  private identity : Option FileIO.FileIdentity := none
  private headerPrefix : ByteArray := ByteArray.empty
  private unterminatedSize : Option Nat := none
  private importDir : Option FilePath := none
  leaf : Option String := none

private def insert (session : State) (entry : Json) : Except String State := do
  let id ← entry.getObjValAs? String "id"
  let parent ← entry.getObjValAs? (Option String) "parentId"
  if id.isEmpty || session.byId.contains id then throw "Invalid or duplicate session entry ID"
  if parent.any (!session.byId.contains ·) then throw "Unknown parent in session entry"
  let _ ← entry.getObjValAs? String "type"
  let _ ← entry.getObjValAs? String "timestamp"
  return { session with
    entries := session.entries.push entry
    byId := session.byId.insert id entry
    leaf := some id }

def create (cwd : FilePath) (dir : Option FilePath := none) (parent : Option String := none) : IO State := do
  let id ← uuid
  let timestamp ← isoTime
  let header := Json.mkObj [("type", toJson "session"), ("version", toJson (3 : Nat)),
    ("id", toJson id), ("timestamp", toJson timestamp), ("cwd", toJson cwd.toString)]
  let header := parent.elim header fun path => header.setObjVal! "parentSession" (toJson path)
  let path := dir.map fun dir => dir / s!"{(timestamp.replace ":" "-").replace "." "-"}_{id}.jsonl"
  return { path, header }

private def withoutBom (line : String) : String :=
  (line.dropPrefix (String.singleton (Char.ofNat 0xfeff))).toString

private def headerParts (data : String) : Except String (Json × List String × String) := do
  let lines := data.splitOn "\n"
  let blank := lines.takeWhile (· |> withoutBom |> String.trimAscii |>.isEmpty)
  let line :: rest := lines.drop blank.length | throw "Empty session"
  let header ← Compat.Json.parse (withoutBom line)
  unless str header "type" == "session" do throw "Expected a Pi session header"
  let _ ← header.getObjValAs? String "id"
  return (header, rest, String.intercalate "\n" (blank ++ [line]))

private def decode (data : String) : Except String (Json × List String × String) := do
  let (header, rest, rawHeader) ← headerParts data
  let _ ← header.getObjValAs? String "timestamp"
  let _ ← header.getObjValAs? String "cwd"
  return (header, rest.filter (! ·.trimAscii.isEmpty), rawHeader)

def parse (data : String) (path : Option FilePath := none) : Except String State := do
  let (header, rest, _) ← decode data
  unless header.getObjValAs? Nat "version" matches .ok 3 do throw "Expected a Pi v3 session header"
  rest.foldlM (fun session line => Compat.Json.parse line >>= insert session) { path, header }

private def migrate (header : Json) (version : Nat) (lines : List String) : Except String State := do
  let entries ← lines.toArray.mapM Compat.Json.parse
  let id (index : Nat) := s!"legacy-{index}"
  let mut result : State := { path := none, header := header.setObjVal! "version" (toJson (3 : Nat)) }
  for i in [:entries.size] do
    let mut entry := entries[i]!
    let _ ← entry.getObj?
    if version == 1 then
      entry := (entry.setObjVal! "id" (toJson (id (i + 1)))).setObjVal! "parentId"
        (if i == 0 then .null else toJson (id i))
      if str entry "type" == "compaction" then
        if let .ok index := entry.getObjValAs? Nat "firstKeptEntryIndex" then
          if index > 0 && index <= entries.size then
            entry := entry.setObjVal! "firstKeptEntryId" (toJson (id index))
    if str entry "type" == "message" && str (get entry "message") "role" == "hookMessage" then
      entry := entry.setObjVal! "message" ((get entry "message").setObjVal! "role" (toJson "custom"))
    result ← insert result entry
  return result

private def malformedTailStart (bytes : ByteArray) : Option Nat := Id.run do
  let mut stop := bytes.size
  while stop > 0 && #[9, 10, 13, 32].contains bytes[stop - 1]! do stop := stop - 1
  let mut start := stop
  while start > 0 && bytes[start - 1]! != 10 do start := start - 1
  if start == 0 then return none
  let line := String.fromUTF8? (bytes.extract start stop)
  return if (line.bind (Compat.Json.parse · |>.toOption)).isSome then none else some start

def load (path : FilePath) (importDir : Option FilePath := none) : IO State := do
  let (identity, bytes) ← FileIO.readRegular path.toString
  let malformedTail := malformedTailStart bytes
  let directory := some (importDir.or path.parent |>.getD ".")
  let parsed : Except String State := do
    let usable := malformedTail.elim bytes (bytes.extract 0 ·)
    let some data := String.fromUTF8? usable | throw "Invalid UTF-8"
    let (header, lines, headerPrefix) ← decode data
    let version ← if (get header "version").isNull then pure 1 else header.getObjValAs? Nat "version"
    if version == 1 || version == 2 then
      let result ← migrate header version lines
      return { result with path := some path, importDir := directory }
    unless version == 3 do throw s!"Unsupported session version {version}"
    let result ← lines.foldlM (fun session line => Compat.Json.parse line >>= insert session) { path := some path, header }
    -- Preserve the damaged file and keep the next append from making its bad line interior.
    if malformedTail.isSome then return { result with importDir := directory }
    return { result with
      identity := some identity
      headerPrefix := headerPrefix.toUTF8
      unterminatedSize := if data.endsWith "\n" then none else some bytes.size }
  match parsed with
  | .ok result =>
    if malformedTail.isSome then
      (← IO.getStderr).putStrLn s!"Warning: skipped malformed final JSONL record in {path}"
    return result
  | .error error => throw (IO.userError s!"Cannot load session {path}: {error}")

def serialize (session : State) : String :=
  String.join ((session.entries.toList.map (fun e => e.compress ++ "\n")).cons (session.header.compress ++ "\n"))

private def recentPaths (dir : FilePath) : IO (Array FilePath) := do
  let files ← try dir.readDir catch
    | .noFileOrDirectory .. => return #[]
    | err => throw err
  let mut candidates := #[]
  for item in files do
    if item.fileName.endsWith ".jsonl" then
      if let some info ← (try some <$> item.path.metadata catch _ => pure none) then
        if info.type == .file then
          candidates := candidates.push (info.modified, item.path)
  return (candidates.qsort (fun a b => compare a.1 b.1 == .gt)).map Prod.snd

private def canonicalCwd (cwd : FilePath) : IO FilePath := do
  let absolute ← Tools.absolutePath "/" cwd.toString
  try IO.FS.realPath absolute catch _ => pure absolute

private def matchesCwd (header : Json) (cwd : FilePath) : IO Bool := do
  let stored := FilePath.mk (str header "cwd")
  if !stored.isAbsolute || stored.toString.contains '\x00' then return false
  return (← canonicalCwd stored) == cwd

private def pathMatchesCwd (cwd path : FilePath) : IO Bool := do
  let header ← try
    let handle ← IO.FS.Handle.mk path .read
    let mut line ← handle.getLine
    while !(line.isEmpty) && (withoutBom line).trimAscii.isEmpty do line ← handle.getLine
    pure ((headerParts line).toOption.map Prod.fst)
  catch _ => pure none
  if let some header := header then matchesCwd header cwd else pure false

def pathsForCwd (dir cwd : FilePath) : IO (Array FilePath) := do
  let cwd ← canonicalCwd cwd
  (← recentPaths dir).filterM (pathMatchesCwd cwd)

def loadForCwd (path cwd : FilePath) (importDir : Option FilePath := none) : IO State := do
  let saved ← load path importDir
  unless ← matchesCwd saved.header (← canonicalCwd cwd) do
    throw (IO.userError s!"Session belongs to another working directory: {path}")
  return saved

def latest (dir cwd : FilePath) : IO (Option State) := do
  let canonical ← canonicalCwd cwd
  for path in ← recentPaths dir do
    if ← pathMatchesCwd canonical path then return some (← loadForCwd path cwd (some dir))
  return none

def branch (session : State) (entry : Option String) : Except String State :=
  if entry.any (!session.byId.contains ·) then .error "Unknown session entry"
  else .ok { session with leaf := entry }

private def persistNew (session : State) : IO State := do
  let some path := session.path | return session
  unless session.entries.any (fun e => str e "type" == "message" &&
    ["user", "assistant"].contains (str (get e "message") "role")) do return session
  if let some dir := path.parent then IO.FS.createDirAll dir
  let identity ← FileIO.createSession path.toString (serialize session).toUTF8
  return { session with identity := some identity, headerPrefix := session.header.compress.toUTF8 }

def append (session : State) (payload : Json) : IO State := do
  let mut session := session
  if let some source := session.path then
    if let some dir := session.importDir then
      let target ← create ⟨str session.header "cwd"⟩ (some dir)
      session := { session with
        path := target.path
        importDir := none
        header := target.header.setObjVal! "parentSession" (toJson source.toString) }
  let fields ← IO.ofExcept payload.getObj?
  let mut id := hex (← IO.getRandomBytes 4)
  while session.byId.contains id do id ← uuid
  let entry := Json.mkObj (fields.toList ++ [("id", toJson id), ("parentId", toJson session.leaf),
    ("timestamp", toJson (← isoTime))])
  session ← IO.ofExcept (insert session entry)
  if let (some path, some identity) := (session.path, session.identity) then
    let separator := if session.unterminatedSize.isSome then "\n" else ""
    FileIO.appendSession path.toString identity (separator ++ entry.compress ++ "\n").toUTF8
      session.headerPrefix session.unterminatedSize
    return { session with unterminatedSize := none }
  persistNew session

def appendMessage (session : State) (message : Message) : IO State :=
  append session (Json.mkObj [("type", toJson "message"), ("message", toJson message)])

def activeEntries (session : State) : List Json := Id.run do
  let mut entries := []
  let mut next := session.leaf
  while let some id := next do
    let some entry := session.byId[id]? | break
    entries := entry :: entries
    next := (entry.getObjValAs? (Option String) "parentId").toOption.join
  return entries

def selectedModel (session : State) : Option (String × String) :=
  (activeEntries session).reverse.findSome? fun entry =>
    let msg := get entry "message"
    let (provider, model) := if str entry "type" == "model_change" then
        (str entry "provider", str entry "modelId")
      else if str entry "type" == "message" && str msg "role" == "assistant" then
        (str msg "provider", str msg "model")
      else ("", "")
    if provider.isEmpty || model.isEmpty then none else some (provider, model)

def selectedThinking (session : State) : Option String :=
  (activeEntries session).reverse.findSome? fun e =>
    if str e "type" == "thinking_level_change" then some (str e "thinkingLevel") else none

private def storedMessage (entry : Json) : Except String Message := fromJson? (get entry "message")

def projected (session : State) (raw : Bool := false) : Except String (Array (Json × Message)) := do
  let mut entries := (activeEntries session)
  unless raw do
    if let some compact := entries.reverse.find? (fun e => str e "type" == "compaction") then
      let id := str compact "id"
      let before := entries.takeWhile (fun e => str e "id" != id)
      let kept := (before.dropWhile (fun e => str e "id" != str compact "firstKeptEntryId")).filter fun e =>
        str (get e "message") "role" != "system" && str e "type" != "compaction"
      entries := compact :: (kept ++ ((entries.drop before.length).drop 1))
  let edits := entries.foldl (init := ({} : Std.HashMap String Json)) fun map entry =>
    if !raw && str entry "type" == "context_edit" then map.insert (str entry "targetId") (get entry "replacement")
    else map
  let mut result := #[]
  for entry in entries do
    let date := str entry "timestamp"
    let parsed := (timestampFormat.parse date).toOption.or (DateTime.fromISO8601String date).toOption
    let timestamp := (parsed.map (fun date => date.toTimestamp.toMillisecondsSinceUnixEpoch.val.toNat)).getD 0
    let replacement := edits[str entry "id"]?
    if replacement == some .null then continue
    let replacement := replacement.map fun value => (value.getObjVal? "content").toOption.getD value
    match str entry "type" with
    | "message" =>
      if let some value := replacement then
        let message := get entry "message"
        let role := str message "role"
        let value := if (role == "assistant" || role == "toolResult") && value.getStr?.isOk then
          toJson (#[.text { text := value.getStr?.toOption.getD "" }] : Array ContentBlock)
        else value
        if ["user", "assistant", "toolResult", "custom"].contains role then
          result := result.push (entry, ← fromJson? (message.setObjVal! "content" value))
        else
          result := result.push (entry, ← storedMessage entry)
      else
        result := result.push (entry, ← storedMessage entry)
    | "branch_summary" =>
      result := result.push (entry, .branchSummary { summary := str entry "summary", fromId := get entry "fromId", timestamp })
    | "compaction" =>
      if !raw && !(get entry "systemMessage").isNull then
        result := result.push (entry, ← fromJson? (get entry "systemMessage"))
      result := result.push (entry, .compactionSummary {
        summary := str entry "summary"
        timestamp
        usage := (entry.getObjValAs? Usage "usage").toOption
        tokensBefore := (entry.getObjValAs? Nat "tokensBefore").toOption.getD 0 })
    | "custom_message" =>
      result := result.push (entry, .custom {
        customType := str entry "customType"
        content := ← fromJson? (replacement.getD (get entry "content"))
        display := (entry.getObjValAs? Bool "display").toOption.getD false
        timestamp })
    | _ => pure ()
  return result

def messages (session : State) : Except String (Array Message) :=
  (·.map Prod.snd) <$> projected session

def fork (session : State) (cwd : FilePath) (dir : Option FilePath) : IO State := do
  let target ← create cwd dir
  let header := session.path.elim target.header fun path => target.header.setObjVal! "parentSession" (toJson path.toString)
  let result ← IO.ofExcept ((activeEntries session).foldlM insert { target with header })
  persistNew result

end LeanPi.Session
