import LeanPi.Tools.Definitions

namespace LeanPi.Tools
open Lean

private def killGroup {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) : IO Unit := do
  let _ ← IO.Process.output { cmd := "/bin/kill", args := #["-KILL", "--", s!"-{child.pid}"] }
  pure ()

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

structure BashResult where
  output : String
  exitCode : Option Int := none
  cancelled : Bool := false
  truncated : Bool := false
  fullOutputPath : Option String := none
  deriving ToJson

private def runBash (cwd : System.FilePath) (command : String) (timeout : Option JsonNumber)
    (cancelled : BaseIO Bool) (update : String → IO Unit) : IO (BashResult × String) := do
  if command.contains '\x00' then throw (IO.userError "Invalid shell command")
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
      cmd := "/bin/bash", args := #["-c", "exec > \"$1\" 2>&1; exec /bin/bash -c \"$2\"", "leanpi", path.toString, command]
      cwd := some cwd, setsid := true, stdin := .null, stdout := .null, stderr := .null }
    let exited ← IO.mkRef (none : Option UInt32)
    let mut read := 0
    let mut lines := 0
    let mut lastLineBytes := 0
    let mut currentLineBytes := 0
    let mut tail := ByteArray.empty
    let mut status := ""
    try
      while true do
        if status.isEmpty then
          if ← cancelled then
            status := "Command aborted"
          else if deadline.any (· <= (← IO.monoMsNow)) then
            status := s!"Command timed out after {(toJson timeout).compress} seconds"
          if !status.isEmpty then
            killGroup child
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
              status := if code > 255 then "Command terminated without an exit code" else s!"Command exited with code {code}"
            break
          IO.sleep 10
    finally
      -- Background jobs must not outlive the tool's process group.
      killGroup child
      if (← exited.get).isNone then
        let _ ← child.wait
    if currentLineBytes > 0 then
      lastLineBytes := currentLineBytes
      lines := lines + 1
    let truncated := read > maxBytes || lines > maxLines
    let output ← if truncated then do
        keep.set true
        pure (clipTail tail lines lastLineBytes path)
      else pure (String.fromUTF8Lossy tail)
    let wasCancelled := status == "Command aborted"
    let code ← exited.get
    let exitCode := if wasCancelled then none else code.filter (· <= 255) |>.map (Int.ofNat ∘ UInt32.toNat)
    let result : BashResult := {
      output, exitCode, cancelled := wasCancelled, truncated
      fullOutputPath := if truncated then some path.toString else none }
    return (result, status)
  finally
    unless ← keep.get do IO.FS.removeFile path

def executeBash (cwd : System.FilePath) (command : String) (cancelled : BaseIO Bool)
    (update : String → IO Unit) : IO BashResult := do
  if ← cancelled then return { output := "", cancelled := true }
  return (← runBash cwd command none cancelled update).1

def bash (cwd : System.FilePath) (call : ToolCall) (cancelled : BaseIO Bool)
    (update : String → IO Unit) : IO (Array ContentBlock × Bool) := do
  let command ← argument (α := String) call "command"
  let timeout ← optionalArgument (α := JsonNumber) call "timeout"
  let (result, status) ← runBash cwd command timeout cancelled update
  let output := if result.output.isEmpty && (status.isEmpty || status.startsWith "Command exited")
    then "(no output)" else result.output
  let output := if status.isEmpty then output else
    if output.isEmpty then status else output ++ "\n\n" ++ status
  return (text output, !status.isEmpty)

end LeanPi.Tools
