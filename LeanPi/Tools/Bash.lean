import LeanPi.Tools.Definitions

namespace LeanPi.Tools
open Lean

@[extern "leanpi_bash_kill_group"] private opaque killGroup (pid : UInt32) (childLive : Bool) : IO Unit

private def clipTail (bytes : ByteArray) (totalLines lastLineBytes : Nat)
    (path : System.FilePath) : String := Id.run do
  let endByte := bytes.size - (if bytes[bytes.size - 1]! == 10 then 1 else 0)
  let budgetStart := endByte - maxBytes
  let mut start := budgetStart
  if lastLineBytes > maxBytes then
    while start < endByte && (bytes[start]! &&& 192) == 128 do
      start := start + 1
    let last := String.fromUTF8Lossy (bytes.extract start endByte)
    return s!"{last}\n\n[Showing last {formatSize last.utf8ByteSize} of line {totalLines} (line is {formatSize lastLineBytes}). Full output: {path}]"
  if start > 0 && bytes[start - 1]! != 10 then
    while start < endByte && bytes[start]! != 10 do
      start := start + 1
    start := start + 1
  let all := (String.fromUTF8Lossy (bytes.extract start endByte)).splitOn "\n"
  let clipped := all.drop (all.length - maxLines)
  let first := totalLines - clipped.length + 1
  let reason := if clipped.length == maxLines then "" else " (50.0KB limit)"
  return s!"{String.intercalate "\n" clipped}\n\n[Showing lines {first}-{totalLines} of {totalLines}{reason}. Full output: {path}]"

def bash (cwd : System.FilePath) (call : ToolCall) (cancelled : BaseIO Bool)
    (update : String → IO Unit) (shellPath shellCommandPrefix : Option String := none) :
    IO (Array ContentBlock × Bool) := do
  let command ← argument (α := String) call "command"
  let command := if let some setup := shellCommandPrefix.filter (! ·.isEmpty) then setup ++ "\n" ++ command else command
  let shell := (shellPath.filter (! ·.isEmpty)).getD "/bin/bash"
  if command.contains '\x00' || shell.contains '\x00' then throw (IO.userError "Invalid shell command or path")
  let shell := (cwd / shell).toString
  let timeout ← optionalArgument (α := JsonNumber) call "timeout"
  let deadline ← timeout.mapM fun value => do
    let seconds := value.toFloat
    unless seconds.isFinite && seconds > 0 do
      throw (IO.userError "Invalid timeout: must be a finite number of seconds")
    if seconds > 2147483.647 then
      throw (IO.userError "Invalid timeout: maximum is 2147483.647 seconds")
    return (← IO.monoMsNow) + max 1 ((seconds * 1000).toUInt64.toNat)
  checkAbort cancelled
  let (_, path) ← IO.FS.createTempFile
  let keep ← IO.mkRef false
  try
    let handle ← IO.FS.Handle.mk path .read
    let child ← IO.Process.spawn {
      cmd := "/bin/sh", args := #["-c", "exec > \"$1\" 2>&1; exec \"$2\" -c \"$3\"", "leanpi", path.toString, shell, command]
      cwd := some cwd, setsid := true, stdin := .null, stdout := .null, stderr := .null }
    let exited ← IO.mkRef (none : Option UInt32)
    let mut read := 0
    let mut lines := 0
    let mut lastLineBytes := 0
    let mut currentLineBytes := 0
    let mut tail := ByteArray.empty
    let mut status := ""
    let mut isError := false
    try
      while true do
        if status.isEmpty then
          if ← cancelled then
            status := "Command aborted"
          else if deadline.any (· <= (← IO.monoMsNow)) then
            status := s!"Command timed out after {(toJson timeout).compress} seconds"
          if !status.isEmpty then
            isError := true
            killGroup child.pid (← exited.get).isNone
        let available := (← path.metadata).byteSize.toNat - read
        if available > 0 then
          let chunk ← handle.read (min available 16384).toUSize
          read := read + chunk.size
          for byte in chunk do
            if byte == 10 then
              lines := lines + 1
              lastLineBytes := currentLineBytes
              currentLineBytes := 0
            else
              currentLineBytes := currentLineBytes + 1
          tail := tail ++ chunk
          tail := tail.extract (tail.size - maxBytes - 2) tail.size
          update (String.fromUTF8Lossy chunk)
        else
          let code ← match ← exited.get with
            | some code => pure (some code)
            | none => child.tryWait
          if let some code := code then
            exited.set (some code)
            if (← path.metadata).byteSize.toNat > read then continue
            if status.isEmpty && code != 0 then
              isError := true
              status := if code > 255 then "Command terminated without an exit code" else s!"Command exited with code {code}"
            break
          IO.sleep 10
    catch error =>
      killGroup child.pid (← exited.get).isNone
      if (← exited.get).isNone then
        let _ ← child.wait
      throw error
    if currentLineBytes > 0 then
      lastLineBytes := currentLineBytes
      lines := lines + 1
    let output ← if read > maxBytes || lines > maxLines then do
        keep.set true
        pure (clipTail tail lines lastLineBytes path)
      else pure (String.fromUTF8Lossy tail)
    let output := if output.isEmpty && !isError then "(no output)" else output
    let output := if output.isEmpty && status.startsWith "Command exited" then "(no output)" else output
    let output := if status.isEmpty then output else
      if output.isEmpty then status else output ++ "\n\n" ++ status
    return (text output, isError)
  finally
    unless ← keep.get do IO.FS.removeFile path

end LeanPi.Tools
