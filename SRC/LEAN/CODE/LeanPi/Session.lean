import CODE.LeanPi.Types
import CODE.LeanPi.Tools.Files
import Std.Time.Format
import Std.Data.HashMap
import CODE.LeanPi.Compat.Json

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

/-- Add an entry with a new, non-empty id whose parent, if any, is already present.
`checkParent := false` is a mutant for the ledger's traces; production never passes it. -/
private def insert (session : State) (entry : Json) (checkParent : Bool := true) : Except String State := do
  let id ← entry.getObjValAs? String "id"
  let parent ← entry.getObjValAs? (Option String) "parentId"
  if id.isEmpty || session.byId.contains id then throw "Invalid or duplicate session entry ID"
  if checkParent && parent.any (!session.byId.contains ·) then throw "Unknown parent in session entry"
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

/-- An entry's parent id, or `none` for a root. -/
def parentOf (entry : Json) : Option String :=
  (entry.getObjValAs? (Option String) "parentId").toOption.join

/-- Follow parent links from `next`, prepending each entry to `acc`, for at most `fuel` steps. -/
private def ancestors (byId : Std.HashMap String Json) : Nat → Option String → List Json → List Json
  | 0, _, acc => acc
  | _ + 1, none, acc => acc
  | fuel + 1, some id, acc =>
    match byId[id]? with
    | none => acc
    | some entry => ancestors byId fuel (parentOf entry) (entry :: acc)

/-- The entries from the root to the leaf. Every parent comes before its child, so the chain has
at most as many entries as the session, and the fuel never runs out. -/
def activeEntries (session : State) : List Json :=
  ancestors session.byId (session.entries.size + 1) session.leaf []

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

/-- Whether an entry before the last compaction may stay after it: not a system message and not
an earlier compaction. -/
def eligible (entry : Json) : Bool :=
  str (get entry "message") "role" != "system" && str entry "type" != "compaction"

/-- The entries that projection reads, from the active branch `entries`: with no compaction, all
of them; otherwise the last compaction, then the eligible entries from its `firstKeptEntryId` up
to it, then every entry after it. `keepIneligible` and `fromCompactionOnly` are mutants for the
ledger's traces; production never passes them. -/
def projectEntries (entries : List Json) (keepIneligible fromCompactionOnly : Bool := false) :
    List Json :=
  match entries.reverse.find? (fun e => str e "type" == "compaction") with
  | none => entries
  | some compact =>
    let id := str compact "id"
    let before := entries.takeWhile (fun e => str e "id" != id)
    let kept := if fromCompactionOnly then [] else
      (before.dropWhile (fun e => str e "id" != str compact "firstKeptEntryId")).filter fun e =>
        keepIneligible || eligible e
    compact :: (kept ++ ((entries.drop before.length).drop 1))

/-- The replacement that each `context_edit` among `entries` sets for its target. -/
def editsOf (entries : List Json) : Std.HashMap String Json :=
  entries.foldl (init := {}) fun map entry =>
    if str entry "type" == "context_edit" then map.insert (str entry "targetId") (get entry "replacement")
    else map

/-- The entries that projection turns into messages: `projectEntries`, without the entries that a
context edit removes. -/
def visibleEntries (entries : List Json) : List Json :=
  let projectedEntries := projectEntries entries
  let edits := editsOf projectedEntries
  projectedEntries.filter fun entry => edits[str entry "id"]? != some .null

def projected (session : State) (raw : Bool := false) : Except String (Array (Json × Message)) := do
  let active := activeEntries session
  let entries := if raw then active else visibleEntries active
  let edits : Std.HashMap String Json := if raw then {} else editsOf (projectEntries active)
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

/-! ## Theorems

A well-formed session has entries with distinct, non-empty ids, in which every parent comes
before its children, and an id index that maps each id to its entry. `insert_wellFormed`: a
successful `insert` keeps a session well-formed. `projectEntries_split`: after the last
compaction, projection keeps the eligible entries of the active branch from its
`firstKeptEntryId`, in order, then everything after it.
-/

/-- An entry's id, if it has one. -/
def idOf (entry : Json) : Option String := (entry.getObjValAs? String "id").toOption

/-- The entries' ids are distinct and non-empty, and each entry's parent comes before it. -/
inductive Ordered : List Json → Prop
  | nil : Ordered []
  | snoc {entries : List Json} {entry : Json} {id : String} : Ordered entries →
      idOf entry = some id → id ≠ "" → id ∉ entries.filterMap idOf →
      (∀ p, parentOf entry = some p → p ∈ entries.filterMap idOf) → Ordered (entries ++ [entry])

/-- A session is well-formed when its entries are `Ordered` and each id looks up exactly its entry. -/
structure WellFormed (session : State) : Prop where
  ordered : Ordered session.entries.toList
  index : ∀ id entry, session.byId[id]? = some entry ↔
    entry ∈ session.entries.toList ∧ idOf entry = some id

private theorem WellFormed.contains {session : State} (h : WellFormed session) (id : String) :
    session.byId.contains id = true ↔ id ∈ session.entries.toList.filterMap idOf := by
  simp only [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists, List.mem_filterMap]
  exact exists_congr (h.index id)

theorem insert_wellFormed {session next : State} {entry : Json} (h : WellFormed session)
    (hi : insert session entry = .ok next) : WellFormed next := by
  unfold insert at hi
  simp only [bind, Except.bind] at hi
  split at hi
  · simp at hi
  rename_i id hid
  split at hi
  · simp at hi
  rename_i parent hparent
  split at hi
  · simp at hi
  rename_i hnew
  split at hi
  · simp at hi
  rename_i hpar
  split at hi
  · simp at hi
  split at hi
  · simp at hi
  simp only [pure, Except.pure, Except.ok.injEq] at hi
  subst hi
  have hidOf : idOf entry = some id := by unfold idOf; rw [hid]; rfl
  have hnotin : id ∉ session.entries.toList.filterMap idOf := by
    intro hm
    have := (h.contains id).mpr hm
    simp_all
  constructor
  · simp only [Array.toList_push]
    refine .snoc h.ordered hidOf (by simp_all) hnotin ?_
    intro p hp
    apply (h.contains p).mp
    have : parent = some p := by
      unfold parentOf at hp
      rw [hparent] at hp
      exact hp
    subst this
    simpa using hpar
  · intro key value
    simp only [Std.HashMap.getElem?_insert, Array.toList_push, List.mem_append, List.mem_singleton]
    by_cases heq : id = key
    · subst key
      have fresh : ∀ e ∈ session.entries.toList, idOf e ≠ some id := fun e he hid =>
        hnotin (List.mem_filterMap.mpr ⟨e, he, hid⟩)
      simp
      grind
    · simp [heq, h.index]
      grind

/-- With an exact lookup for every entry in an ordered prefix, both fuel budgets suffice to
follow any parent chain in that prefix. Each parent lies in a strictly shorter prefix. -/
private theorem Ordered.ancestors_eq {entries : List Json} (ordered : Ordered entries)
    (byId : Std.HashMap String Json)
    (lookup : ∀ e ∈ entries, ∀ id, idOf e = some id → byId[id]? = some e)
    (id : String) (present : id ∈ entries.filterMap idOf) (acc : List Json)
    (n m : Nat) (hn : entries.length < n) (hm : entries.length < m) :
    ancestors byId n (some id) acc = ancestors byId m (some id) acc := by
  induction ordered generalizing id acc n m with
  | nil => simp at present
  | @snoc prior entry key _ hid _ _ parents ih =>
    have oldLookup : ∀ e ∈ prior, ∀ k, idOf e = some k → byId[k]? = some e :=
      fun e he => lookup e (List.mem_append_left _ he)
    simp only [List.length_append, List.length_singleton] at hn hm
    by_cases last : key = id
    · subst id
      have hit := lookup entry (by simp) key hid
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp only [ancestors, hit]
      cases hp : parentOf entry with
      | none => cases n <;> cases m <;> rfl
      | some p => exact ih oldLookup p (parents p hp) _ n m (by omega) (by omega)
    · have old : id ∈ prior.filterMap idOf := by simpa [hid, last, Ne.symm last] using present
      exact ih oldLookup id old acc n m (by omega) (by omega)

/-- Extra fuel cannot extend the active branch of a well-formed session. -/
theorem activeEntries_fuel {session : State} (h : WellFormed session) (extra : Nat) :
    ancestors session.byId (session.entries.size + 1 + extra) session.leaf [] =
      activeEntries session := by
  unfold activeEntries
  cases hl : session.leaf with
  | none => simp [Nat.add_right_comm session.entries.size 1 extra, ancestors]
  | some id =>
    cases hit : session.byId[id]? with
    | none => simp [Nat.add_right_comm session.entries.size 1 extra, ancestors, hit]
    | some e =>
      have he := (h.index id e).mp hit
      apply h.ordered.ancestors_eq session.byId (fun e he k hk => (h.index k e).mpr ⟨he, hk⟩)
        id (List.mem_filterMap.mpr ⟨e, he⟩)
      all_goals simp +arith

/-- The anchor names an entry before the last compaction on the active branch. If the anchor
is the compaction itself, missing, or off-branch, projection keeps only the compaction and
the entries after it (see `projectEntries_noAnchor`). -/
theorem projectEntries_split (pre kept post : List Json) (first compaction : Json)
    (hc : str compaction "type" = "compaction")
    (hpost : ∀ e ∈ post, str e "type" ≠ "compaction")
    (hfirst : str compaction "firstKeptEntryId" = str first "id")
    (hpre : ∀ e ∈ pre, str e "id" ≠ str first "id")
    (hid : ∀ e ∈ pre ++ first :: kept, str e "id" ≠ str compaction "id") :
    projectEntries (pre ++ first :: kept ++ compaction :: post) =
      compaction :: ((first :: kept).filter eligible ++ post) := by
  have hfind : (pre ++ first :: kept ++ compaction :: post).reverse.find?
      (fun e => str e "type" == "compaction") = some compaction := by
    rw [List.reverse_append, List.find?_append]
    have : post.reverse.find? (fun e => str e "type" == "compaction") = none := by
      rw [List.find?_eq_none]; intro e he; simpa using hpost e (List.mem_reverse.mp he)
    simp [this, hc]
  have htake : (pre ++ first :: kept ++ compaction :: post).takeWhile
      (fun e => str e "id" != str compaction "id") = pre ++ first :: kept := by
    rw [List.takeWhile_append_of_pos]
    · simp
    · intro e he; simpa using hid e he
  have hdrop : (pre ++ first :: kept).dropWhile (fun e => str e "id" != str first "id") =
      first :: kept := by
    rw [List.dropWhile_append_of_pos]
    · simp
    · intro e he; simpa using hpre e he
  simp only [projectEntries, hfind, htake, hfirst, hdrop, Bool.false_or]
  simp [List.drop_append]
  omega

/-- No earlier active-branch entry has the anchor id, including when the compaction names itself. -/
theorem projectEntries_noAnchor (pre post : List Json) (c : Json) (hc : str c "type" = "compaction")
    (last : ∀ e ∈ post, str e "type" ≠ "compaction")
    (fresh : ∀ e ∈ pre, str e "id" ≠ str c "id")
    (absent : ∀ e ∈ pre, str e "id" ≠ str c "firstKeptEntryId") :
    projectEntries (pre ++ c :: post) = c :: post := by
  have tail : post.reverse.find? (fun e => str e "type" == "compaction") = none := by
    rw [List.find?_eq_none]; simpa using last
  have drop := List.dropWhile_append_of_pos (l₂ := []) (p := fun e => str e "id" != str c "firstKeptEntryId")
    (by simpa using absent : ∀ e ∈ pre, _)
  have take := List.takeWhile_append_of_pos (l₂ := c :: post) (p := fun e => str e "id" != str c "id")
    (by simpa using fresh : ∀ e ∈ pre, _)
  simp at drop take
  simp [projectEntries, List.find?_append, tail, hc, take, drop]

/-- Projection after context edits: `visibleEntries` reads the entries of `projectEntries_split`,
without those that a context edit among them removes. -/
theorem visibleEntries_split (pre kept post : List Json) (first compaction : Json)
    (hc : str compaction "type" = "compaction")
    (hpost : ∀ e ∈ post, str e "type" ≠ "compaction")
    (hfirst : str compaction "firstKeptEntryId" = str first "id")
    (hpre : ∀ e ∈ pre, str e "id" ≠ str first "id")
    (hid : ∀ e ∈ pre ++ first :: kept, str e "id" ≠ str compaction "id") :
    visibleEntries (pre ++ first :: kept ++ compaction :: post) =
      let entries := compaction :: ((first :: kept).filter eligible ++ post)
      entries.filter fun e => (editsOf entries)[str e "id"]? != some .null := by
  simp only [visibleEntries, projectEntries_split pre kept post first compaction hc hpost hfirst hpre hid]

/-! ## Build-time checks

Each `ledger:` comment names a part of a row of `FV-LEDGER.md`.
-/

/-- `activeEntries` as it was written before, with a `while` loop: the checks below compare the
two on the session fixture. -/
private def activeEntriesLoop (session : State) : List Json := Id.run do
  let mut entries := []
  let mut next := session.leaf
  while let some id := next do
    let some entry := session.byId[id]? | break
    entries := entry :: entries
    next := (entry.getObjValAs? (Option String) "parentId").toOption.join
  return entries

private def fixture : Except String State :=
  parse (include_str "../../testdata/session-v3.jsonl")

-- Both versions of `activeEntries` agree on the fixture, from every leaf.
#guard match fixture with
  | .ok s => s.entries.size > 3 && activeEntries s == activeEntriesLoop s &&
      s.entries.all fun e =>
        match branch s (some (str e "id")) with
        | .ok b => activeEntries b == activeEntriesLoop b
        | .error _ => false
  | .error _ => false

private def entry (id : String) (parent : Option String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj ([("type", toJson "message"), ("id", toJson id), ("parentId", toJson parent),
    ("timestamp", toJson "2024-12-03T14:00:00.000Z")] ++ fields)

private def empty : State := { path := none, header := Json.mkObj [] }

private def inserts (entries : List Json) (checkParent := true) : Except String State :=
  entries.foldlM (fun s e => insert s e checkParent) empty

-- ledger: T3 canary
#guard (inserts [entry "a" none, entry "b" (some "a")]).isOk &&
  !(inserts [entry "a" none, entry "b" (some "missing")]).isOk &&
  !(inserts [entry "a" none, entry "a" none]).isOk

-- ledger: T3 mutant
#guard (inserts [entry "a" none, entry "b" (some "missing")] (checkParent := false)).isOk

private def role (r : String) : List (String × Json) := [("message", Json.mkObj [("role", toJson r)])]

private def compactionEntry (id parent firstKept : String) : Json :=
  Json.mkObj [("type", toJson "compaction"), ("id", toJson id), ("parentId", toJson parent),
    ("firstKeptEntryId", toJson firstKept), ("timestamp", toJson "2024-12-03T14:00:00.000Z")]

/-- An active branch: two old messages, the first kept message, an earlier compaction, a system message, a bash record
appended while the compaction summarized, the compaction, and a later message. -/
private def branchEntries : List Json :=
  [entry "u1" none (role "user"), entry "a1" (some "u1") (role "assistant"),
    entry "u2" (some "a1") (role "user"), compactionEntry "c0" "u2" "u2",
    entry "s1" (some "c0") (role "system"),
    entry "b1" (some "s1") (role "bashExecution"), compactionEntry "c1" "b1" "u2",
    entry "u3" (some "c1") (role "user")]

private def ids (entries : List Json) : List String := entries.map (str · "id")

-- ledger: T4 canary
#guard ids (projectEntries branchEntries) == ["c1", "u2", "b1", "u3"] &&
  ids (visibleEntries (branchEntries ++ [Json.mkObj [("type", toJson "context_edit"),
    ("id", toJson "e1"), ("targetId", toJson "u3"), ("replacement", Json.null)]])) == ["c1", "u2", "b1", "e1"]

-- Pi writes the compaction's own id when no earlier entry is kept.
-- ledger: T4 canary
#guard ids (projectEntries [entry "old" none, compactionEntry "c" "old" "c",
  entry "later" (some "c")]) == ["c", "later"]

-- ledger: T4 mutant
#guard ids (projectEntries branchEntries (keepIneligible := true)) == ["c1", "u2", "c0", "s1", "b1", "u3"]

-- The RPC `compact` command commits its entry on the live session, after any record appended
-- while it summarized; that record lies between `firstKeptEntryId` and the compaction, and stays.

-- ledger: R5 verdict
#guard (projectEntries branchEntries).any (str · "id" == "b1")

-- ledger: R5 canary
#guard (ids branchEntries).contains "b1" && (ids branchEntries).idxOf "b1" < (ids branchEntries).idxOf "c1"

-- ledger: R5 mutant
#guard !(projectEntries branchEntries (fromCompactionOnly := true)).any (str · "id" == "b1")

end LeanPi.Session
