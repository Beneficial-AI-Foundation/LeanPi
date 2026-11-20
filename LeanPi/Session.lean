import LeanPi.Types
import Std.Time.Format
import Std.Data.HashMap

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

private def uuid : IO String := do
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
  private needsNewline : Bool := false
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
  if let some path := path then
    if let some dir := path.parent then IO.FS.createDirAll dir
    IO.FS.writeFile path (header.compress ++ "\n")
  return { path, header }

def parse (data : String) (path : Option FilePath := none) : Except String State := do
  let data := if data.startsWith (String.singleton (Char.ofNat 0xfeff)) then (data.drop 1).toString else data
  let header :: rest := (data.splitOn "\n").filter (! ·.trimAscii.isEmpty) | throw "Empty session"
  let header ← Json.parse header
  unless str header "type" == "session" && header.getObjValAs? Nat "version" matches .ok 3 do
    throw "Expected a Pi v3 session header"
  let _ ← header.getObjValAs? String "id"
  let _ ← header.getObjValAs? String "timestamp"
  let _ ← header.getObjValAs? String "cwd"
  rest.foldlM (fun session line => Json.parse line >>= insert session)
    { path, header, needsNewline := !data.endsWith "\n" }

def load (path : FilePath) : IO State := do
  let handle ← IO.FS.Handle.mk path .read
  handle.lock (exclusive := false)
  try IO.ofExcept (parse (← handle.readToEnd) (some path))
  finally handle.unlock

def serialize (session : State) : String :=
  String.join ((session.entries.toList.map (fun e => e.compress ++ "\n")).cons (session.header.compress ++ "\n"))

def recentPaths (dir : FilePath) : IO (Array FilePath) := do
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

def latest (dir : FilePath) (cwd : FilePath) : IO (Option State) := do
  for path in ← recentPaths dir do
    if let some session ← (try some <$> load path catch _ => pure none) then
      if str session.header "cwd" == cwd.toString then return some session
  return none

def branch (session : State) (entry : Option String) : Except String State :=
  if entry.any (!session.byId.contains ·) then .error "Unknown session entry"
  else .ok { session with leaf := entry }

def append (session : State) (payload : Json) : IO State := do
  let fields ← IO.ofExcept payload.getObj?
  let mut id := hex (← IO.getRandomBytes 4)
  while session.byId.contains id do id ← uuid
  let entry := Json.mkObj (fields.toList ++ [("id", toJson id), ("parentId", toJson session.leaf),
    ("timestamp", toJson (← isoTime))])
  let session ← IO.ofExcept (insert session entry)
  if let some path := session.path then
    let handle ← IO.FS.Handle.mk path .append
    handle.lock
    try
      let separator := if session.needsNewline then "\n" else ""
      handle.putStr (separator ++ entry.compress ++ "\n")
      handle.flush
    finally handle.unlock
  return { session with needsNewline := false }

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

def selectedModel (session : State) : Option (String × String) := do
  let entry ← (activeEntries session).reverse.find? (fun e => str e "type" == "model_change")
  return (str entry "provider", str entry "modelId")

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
    match str entry "type" with
    | "message" =>
      if let some value := replacement then
        let message := get entry "message"
        let role := str message "role"
        let value := if (role == "assistant" || role == "toolResult") && value.getStr?.isOk then
          toJson (#[.text { text := value.getStr?.toOption.getD "" }] : Array ContentBlock)
        else value
        result := result.push (entry, ← fromJson? (message.setObjVal! "content" value))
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
  let target ← create cwd
  let header := session.path.elim target.header fun path => target.header.setObjVal! "parentSession" (toJson path.toString)
  let data := String.join ((activeEntries session).map (fun e => e.compress ++ "\n") |>.cons (header.compress ++ "\n"))
  let path := dir.map fun dir =>
    let timestamp := ((str header "timestamp").replace ":" "-").replace "." "-"
    dir / s!"{timestamp}_{str header "id"}.jsonl"
  let result ← IO.ofExcept (parse data path)
  if let some dir := dir then IO.FS.createDirAll dir
  if let some path := path then IO.FS.writeFile path data
  return result

end LeanPi.Session
