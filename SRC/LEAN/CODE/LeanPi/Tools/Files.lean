import CODE.LeanPi.Compat
import CODE.LeanPi.Tools.Definitions
import CODE.LeanPi.FileIO

namespace LeanPi.Tools
open Lean System

def absolutePath (cwd : FilePath) (path : String) : IO FilePath := do
  if path.contains '\x00' then throw (IO.userError "Invalid path")
  let mut path := path
  if path == "~" || path.startsWith "~/" then
    if let some home ← IO.getEnv "HOME" then
      path := (FilePath.mk home / (path.drop 2).toString).toString
  let parts := ((cwd / path).toString.splitOn "/").foldl (init := []) fun parts part =>
    if part == ".." then parts.drop 1
    else if part.isEmpty || part == "." then parts else part :: parts
  return ⟨"/" ++ String.intercalate "/" parts.reverse⟩

def resolvePath (cwd : FilePath) (path : String) : IO FilePath :=
  absolutePath cwd (if path.startsWith "@" then (path.drop 1).toString else path)

private def withReadError (path : FilePath) (action : IO α) : IO α := do
  try action catch
    | .noFileOrDirectory .. => throw (IO.userError s!"ENOENT: no such file or directory, access '{path}'")
    | err => throw err

private def mimeType (bytes : ByteArray) : Option String :=
  if bytes.size >= 8 && (bytes.extract 0 8).data == #[137, 80, 78, 71, 13, 10, 26, 10] then some "image/png"
  else if bytes.size >= 3 && (bytes.extract 0 3).data == #[255, 216, 255] then some "image/jpeg"
  else if (bytes.extract 0 6).data == "GIF87a".toUTF8.data ||
      (bytes.extract 0 6).data == "GIF89a".toUTF8.data then some "image/gif"
  else if (bytes.extract 0 4).data == "RIFF".toUTF8.data &&
      (bytes.extract 8 12).data == "WEBP".toUTF8.data then some "image/webp"
  else if bytes.size >= 14 && (bytes.extract 0 2).data == "BM".toUTF8.data then some "image/bmp"
  else none

private def base64 (bytes : ByteArray) : String := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8
  let mut out := ByteArray.empty
  for i in [0:bytes.size:3] do
    let a := bytes[i]!.toNat
    let b := if i + 1 < bytes.size then bytes[i + 1]!.toNat else 0
    let c := if i + 2 < bytes.size then bytes[i + 2]!.toNat else 0
    out := out.push alphabet[a / 4]! |>.push alphabet[(a % 4) * 16 + b / 16]!
    out := out.push (if i + 1 < bytes.size then alphabet[(b % 16) * 4 + c / 64]! else 61)
    out := out.push (if i + 2 < bytes.size then alphabet[c % 64]! else 61)
  return String.fromUTF8Lossy out

def imageAttachment? (bytes : ByteArray) : Option ImageContent :=
  (mimeType bytes).map fun mimeType => { data := base64 bytes, mimeType }

def read (cwd : FilePath) (call : ToolCall) (_ : Guard.Permit call) (cancelled : BaseIO Bool) :
    IO (Array ContentBlock) := do
  requireTool call "read"
  let path ← argument (α := String) call "path"
  let offset ← optionalArgument (α := JsonNumber) call "offset"
  let limit ← optionalArgument (α := JsonNumber) call "limit"
  let offsetValue := (offset.map JsonNumber.toFloat).getD 1
  let start := (max 0 (offsetValue - 1)).toUInt64.toNat
  let absolute ← resolvePath cwd path
  checkAbort cancelled
  match (← withReadError absolute absolute.metadata).type with
  | .dir => throw (IO.userError "EISDIR: illegal operation on a directory, read")
  | .file => pure ()
  | _ => throw (IO.userError s!"Cannot read non-regular file: {path}")
  let handle ← IO.FS.Handle.mk absolute .read
  let sample ← handle.read 14
  if let some mimeType := mimeType sample then
    -- shortcut: images are attached at their original size until resizing is available.
    let bytes ← IO.FS.readBinFile absolute
    checkAbort cancelled
    return (text s!"Read image file [{mimeType}]").push (.image { data := base64 bytes, mimeType })
  handle.rewind
  let rangeStart := max 0 (offsetValue - 1)
  let positiveStop := (limit.map JsonNumber.toFloat).filter (· >= 0) |>.map fun n =>
    (rangeStart + n).toUInt64.toNat
  let mut total := 0
  let mut count := 0
  let mut size := 0
  let mut lines := #[]
  let mut truncated := ""
  let mut firstLineBytes := 0
  let mut line := ByteArray.empty
  let mut lineBytes := 0
  repeat
    checkAbort cancelled
    let chunk ← handle.read 16384
    let eof := chunk.isEmpty
    let chunk := if eof then ByteArray.empty.push 10 else chunk
    for byte in chunk do
      let selected := total >= start && positiveStop.all (total < ·)
      if byte == 10 then
        if selected then
          count := count + 1
          if truncated.isEmpty then
            let value := String.fromUTF8Lossy line
            let length := if lineBytes == line.size then value.utf8ByteSize else lineBytes
            let newSize := size + length + (if lines.isEmpty then 0 else 1)
            if (lines.size > maxLines || (lines.size == maxLines && !(eof && lineBytes == 0))) then
              truncated := "lines"
            else if newSize > maxBytes then
              truncated := "bytes"
              if lines.isEmpty then firstLineBytes := length
            else
              size := newSize
              lines := lines.push value
        total := total + 1
        line := ByteArray.empty
        lineBytes := 0
      else if selected && truncated.isEmpty then
        lineBytes := lineBytes + 1
        if lineBytes <= maxBytes then line := line.push byte
    if eof then break
  if start >= total then
    throw (IO.userError s!"Offset {(offset.map (fun v => (toJson v).compress)).getD "1"} is beyond end of file ({total} lines total)")
  -- A negative JavaScript slice end indexes from the end of the file.
  if let some value := limit then
    if value.toFloat < 0 then
      let target := rangeStart + value.toFloat
      let stop := if target < 0 then total - (-target).toUInt64.toNat else target.toUInt64.toNat
      count := min count (stop - start)
      if count <= lines.size then
        lines := lines.extract 0 count
        truncated := ""
  let startLine := start + 1
  if !truncated.isEmpty && firstLineBytes > 0 then
    return text s!"[Line {startLine} is {formatSize firstLineBytes}, exceeds 50.0KB limit.]"
  let output := String.intercalate "\n" lines.toList
  if !truncated.isEmpty then
    let reason := if truncated == "bytes" then " (50.0KB limit)" else ""
    return text s!"{output}\n\n[Showing lines {startLine}-{start + lines.size} of {total}{reason}. Use offset={start + lines.size + 1} to continue.]"
  if limit.isSome && start + count < total then
    return text s!"{output}\n\n[{total - start - count} more lines in file. Use offset={start + count + 1} to continue.]"
  return text output

def write (cwd : FilePath) (call : ToolCall) (_ : Guard.Permit call) (cancelled : BaseIO Bool) :
    IO (Array ContentBlock) := do
  requireTool call "write"
  let path ← argument (α := String) call "path"
  let content ← argument (α := String) call "content"
  let absolute ← resolvePath cwd path
  checkAbort cancelled
  if let some parent := absolute.parent then IO.FS.createDirAll parent
  checkAbort cancelled
  FileIO.writeInPlace absolute.toString content.toUTF8 none
  return text s!"Successfully wrote to {path}"

end LeanPi.Tools
