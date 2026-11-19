import LeanPi.Tools.Definitions
import LeanPi.Tools.Files

namespace LeanPi.Tools
open Lean System

private structure Replacement where
  oldText : String
  newText : String
  deriving FromJson, Inhabited

private def edits (call : ToolCall) : IO (Array Replacement) := do
  let value := (call.arguments.getObjVal? "edits").toOption.getD .null
  let value := (value.getStr?.toOption.bind (fun s => (Json.parse s).toOption)).getD value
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
  let mut locations : Array Match := #[]
  for i in [:input.size] do
    let edit := input[i]!
    let oldText := normalizeLF edit.oldText
    let target := if input.size == 1 then "oldText" else s!"edits[{i}].oldText"
    if oldText.isEmpty then throw (IO.userError s!"{target} must not be empty in {path}.")
    -- shortcut: exact normalized matches only, until Pi's fuzzy whitespace and punctuation matching is implemented.
    let parts := normalized.splitOn oldText
    let count := parts.length - 1
    if count == 0 then
      throw (IO.userError (if input.size == 1 then
        s!"Could not find the exact text in {path}. The old text must match exactly including all whitespace and newlines."
      else s!"Could not find edits[{i}] in {path}. The oldText must match exactly including all whitespace and newlines."))
    if count > 1 then
      throw (IO.userError (if input.size == 1 then
        s!"Found {count} occurrences of the text in {path}. The text must be unique. Please provide more context to make it unique."
      else s!"Found {count} occurrences of edits[{i}] in {path}. Each oldText must be unique. Please provide more context to make it unique."))
    locations := locations.push {
      index := i
      start := parts.head!.utf8ByteSize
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

def edit (cwd : FilePath) (call : ToolCall) (cancelled : BaseIO Bool) : IO (Array ContentBlock) := do
  let path ← argument (α := String) call "path"
  let input ← edits call
  let absolute ← resolvePath cwd path
  checkAbort cancelled
  let original ← try IO.FS.readFile absolute catch
    | .noFileOrDirectory .. => throw (IO.userError s!"Could not edit file: {path}. ENOENT: no such file or directory, access '{absolute}'.")
    | err => throw err
  let updated ← replacements original path input
  checkAbort cancelled
  IO.FS.writeFile absolute updated
  return text s!"Successfully replaced {input.size} block(s) in {path}."

end LeanPi.Tools
