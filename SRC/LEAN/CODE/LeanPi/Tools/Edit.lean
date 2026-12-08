import CODE.LeanPi.Tools.Definitions
import CODE.LeanPi.Tools.Files
import CODE.LeanPi.Compat.Json

namespace LeanPi.Tools
open Lean System

private structure Replacement where
  oldText : String
  newText : String
  deriving FromJson, Inhabited

private def edits (call : ToolCall) : IO (Array Replacement) := do
  let value := (call.arguments.getObjVal? "edits").toOption.getD .null
  let value := (value.getStr?.toOption.bind (fun s => (Compat.Json.parse s).toOption)).getD value
  let legacy := (fromJson? (α := Replacement) call.arguments).toOption
  let replacements := match fromJson? (α := Array Replacement) value with
    | .ok values => values
    | .error _ => ((fromJson? (α := Replacement) value).toOption.toArray)
  let replacements := replacements ++ legacy.toArray
  if replacements.isEmpty then
    throw (IO.userError "Edit tool input is invalid. edits must contain at least one replacement.")
  return replacements

private def normalizeLF (value : String) : String :=
  (value.replace "\r\n" "\n").replace "\r" "\n"

@[extern "leanpi_edit_nfkc"] private opaque nfkc (value : @& String) : IO ByteArray

private def fuzzyForm (value : String) : IO String := do
  let value := String.fromUTF8Lossy (← nfkc value)
  let trim (c : Char) := c == '\t' || c == '\u000b' || c == '\u000c' || c == '\r' ||
    c == ' ' || c == '\u2028' || c == '\u2029' || c == '\ufeff' || c == '\u1680'
  let value := String.intercalate "\n" ((value.splitOn "\n").map (·.dropEndWhile trim |>.toString))
  return value.map fun c =>
    if '\u2018' <= c && c <= '\u201b' then '\''
    else if '\u201c' <= c && c <= '\u201f' then '"'
    else if ('\u2010' <= c && c <= '\u2015') || c == '\u2212' then '-'
    else c

private def hasSecondMatch (value needle : String) : Bool := Id.run do
  if needle.isEmpty then return false
  let some first := value.find? needle | return false
  return ((value.sliceFrom first).drop 1).contains needle

private def crlfOffsets (value : String) : Array Nat := Id.run do
  let mut offset := 0
  let mut offsets := #[]
  let mut previousCR := false
  for char in value.toList do
    if previousCR && char == '\n' then
      offsets := offsets.push (offset - 1)
    else
      offset := offset + char.utf8Size
    previousCR := char == '\r'
  return offsets

private structure Match where
  index : Nat
  start : Nat
  size : Nat
  replacement : String
  deriving Inhabited

private def lineEnding (bytes : ByteArray) (offset : Nat) : String := Id.run do
  let mut lastLf := none
  for i in [:bytes.size] do
    if bytes[i]! == 10 then
      lastLf := some i
      if i >= offset then break
  let some lf := lastLf | return if bytes.data.contains 13 then "\r" else "\n"
  return if lf > 0 && bytes[lf - 1]! == 13 then "\r\n" else "\n"

private def splice (result part : ByteArray) : ByteArray :=
  if !result.isEmpty && !part.isEmpty && result[result.size - 1]! == 13 && part[0]! == 10 then
    result.push 10 ++ part
  else result ++ part

private def replacements (original path : String) (input : Array Replacement) : IO String := do
  let bom := String.singleton (Char.ofNat 0xfeff)
  let (bom, original) := if original.startsWith bom then (bom, (original.drop 1).toString) else ("", original)
  let normalized := normalizeLF original
  let fuzzy ← fuzzyForm normalized
  let mut locations : Array Match := #[]
  for i in [:input.size] do
    let edit := input[i]!
    let oldText := normalizeLF edit.oldText
    let target := if input.size == 1 then "oldText" else s!"edits[{i}].oldText"
    if oldText.isEmpty then throw (IO.userError s!"{target} must not be empty in {path}.")
    let fuzzyNeedle ← fuzzyForm oldText
    if fuzzyNeedle.isEmpty then throw (IO.userError s!"{target} must not be empty after normalization in {path}.")
    if hasSecondMatch normalized oldText || hasSecondMatch fuzzy fuzzyNeedle then
      throw (IO.userError (if input.size == 1 then
        s!"Found multiple occurrences of the text in {path}. The text must be unique. Please provide more context to make it unique."
      else s!"Found multiple occurrences of edits[{i}] in {path}. Each oldText must be unique. Please provide more context to make it unique."))
    -- shortcut: preserve original bytes by replacing exact matches until fuzzy offsets are mapped.
    let some position := normalized.find? oldText |
      throw (IO.userError (if input.size == 1 then
        s!"Could not find the exact text in {path}. The old text must match exactly including all whitespace and newlines."
      else s!"Could not find edits[{i}] in {path}. The oldText must match exactly including all whitespace and newlines."))
    locations := locations.push {
      index := i
      start := position.offset.byteIdx
      size := oldText.utf8ByteSize
      replacement := normalizeLF edit.newText }
  locations := locations.qsort (·.start < ·.start)
  for i in [1:locations.size] do
    let prev := locations[i - 1]!
    let curr := locations[i]!
    if prev.start + prev.size > curr.start then
      throw (IO.userError s!"edits[{prev.index}] and edits[{curr.index}] overlap in {path}. Merge them into one edit or target disjoint regions.")
  let offsets := if original.contains '\r' then crlfOffsets original else #[]
  let raw := original.toUTF8
  let atOffset (offset : Nat) := offset + (offsets.takeWhile (· < offset)).size
  let mut result := bom.toUTF8
  let mut pos := 0
  for m in locations do
    let start := atOffset m.start
    let stop := atOffset (m.start + m.size)
    let eol := if original.contains '\r' then lineEnding raw start else "\n"
    result := splice (splice result (raw.extract pos start)) (m.replacement.replace "\n" eol).toUTF8
    pos := stop
  result := splice result (raw.extract pos raw.size)
  if result.data == (bom ++ original).toUTF8.data then
    throw (IO.userError (if input.size == 1 then
      s!"No changes made to {path}. The replacement produced identical content. This might indicate an issue with special characters or the text not existing as expected."
    else s!"No changes made to {path}. The replacements produced identical content."))
  return String.fromUTF8Lossy result

def edit (cwd : FilePath) (call : ToolCall) (_ : Guard.Permit call) (cancelled : BaseIO Bool) :
    IO (Array ContentBlock) := do
  requireTool call "edit"
  let path ← argument (α := String) call "path"
  let input ← edits call
  let absolute ← resolvePath cwd path
  checkAbort cancelled
  let snapshot ← FileIO.readRegular absolute.toString
  let some original := String.fromUTF8? snapshot.2 |
    throw (IO.userError s!"Cannot edit a file with invalid UTF-8: {path}")
  let updated ← replacements original path input
  checkAbort cancelled
  FileIO.writeInPlace absolute.toString updated.toUTF8 (some snapshot)
  return text s!"Successfully replaced {input.size} block(s) in {path}."

end LeanPi.Tools
