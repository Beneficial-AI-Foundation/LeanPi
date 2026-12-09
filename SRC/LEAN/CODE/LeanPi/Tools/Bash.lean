import CODE.LeanPi.Tools.Files

namespace LeanPi.Tools
open Lean

@[extern "leanpi_bash_kill_group"] private opaque killGroup (pid : UInt32) (childLive : Bool) : IO Unit
@[extern "leanpi_bash_read_pipe"] private opaque readPipe (handle : @& IO.FS.Handle) :
  IO (Option ByteArray)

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
    (cancelled : BaseIO Bool) (update : String → IO Unit)
    (shellPath shellCommandPrefix : Option String := none) : IO (BashResult × String) := do
  let command := if let some setup := shellCommandPrefix.filter (! ·.isEmpty) then setup ++ "\n" ++ command else command
  let shell := (shellPath.filter (! ·.isEmpty)).getD "/bin/bash"
  if command.contains '\x00' || shell.contains '\x00' then throw (IO.userError "Invalid shell command or path")
  if (shell == "~" || shell.startsWith "~/") && !(← IO.getEnv "HOME").any (! ·.isEmpty) then
    throw (IO.userError "Cannot expand shellPath without a home directory")
  let shell ← absolutePath cwd shell
  let deadline ← timeout.mapM fun value => do
    let seconds := value.toFloat
    unless seconds.isFinite && seconds > 0 do
      throw (IO.userError "Invalid timeout: must be a finite number of seconds")
    if seconds > 2147483.647 then
      throw (IO.userError "Invalid timeout: maximum is 2147483.647 seconds")
    return (← IO.monoMsNow) + max 1 ((seconds * 1000).toUInt64.toNat)
  checkAbort cancelled
  let child ← IO.Process.spawn {
    cmd := "/bin/sh", args := #["-c", "exec 2>&1; exec \"$1\" -c \"$2\"", "leanpi", shell.toString, command]
    cwd := some cwd, setsid := true, stdin := .null, stdout := .piped, stderr := .null }
  let exited ← IO.mkRef (none : Option UInt32)
  try
    let (spool, path) ← IO.FS.createTempFile
    let keep ← IO.mkRef false
    try
      let mut read := 0
      let mut lines := 0
      let mut lastLineBytes := 0
      let mut currentLineBytes := 0
      let mut tail := ByteArray.empty
      let mut status := ""
      let mut pipeEnded := false
      let mut idleDeadline := 0
      while true do
        let now ← IO.monoMsNow
        if status.isEmpty then
          if ← cancelled then
            status := "Command aborted"
          else if deadline.any (· <= now) then
            status := s!"Command timed out after {(toJson timeout).compress} seconds"
          if !status.isEmpty then
            killGroup child.pid (← exited.get).isNone
        if (← exited.get).isNone then
          if let some code ← child.tryWait then
            exited.set (some code)
            idleDeadline := now + 100
        unless pipeEnded do
          if let some chunk ← readPipe child.stdout then
            if chunk.isEmpty then
              pipeEnded := true
            else
              spool.write chunk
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
              -- Pi restarts its 100ms grace period whenever inherited output arrives.
              idleDeadline := (← IO.monoMsNow) + 100
              continue
        if let some code ← exited.get then
          if pipeEnded || now >= idleDeadline then
            if status.isEmpty && code != 0 then
              status := if code > 255 then "Command terminated without an exit code" else s!"Command exited with code {code}"
            break
        IO.sleep 10
      spool.flush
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
  catch error =>
    killGroup child.pid (← exited.get).isNone
    if (← exited.get).isNone then
      let _ ← child.wait
    throw error

def executeBash (cwd : System.FilePath) (command : String) (cancelled : BaseIO Bool)
    (update : String → IO Unit) (shellPath shellCommandPrefix : Option String := none) : IO BashResult := do
  if ← cancelled then return { output := "", cancelled := true }
  return (← runBash cwd command none cancelled update shellPath shellCommandPrefix).1

def bash (cwd : System.FilePath) (call : ToolCall) (_ : Guard.Permit call) (cancelled : BaseIO Bool)
    (update : String → IO Unit) (shellPath shellCommandPrefix : Option String := none) :
    IO (Array ContentBlock × Bool) := do
  requireTool call "bash"
  let command ← argument (α := String) call "command"
  let timeout ← optionalArgument (α := JsonNumber) call "timeout"
  let (result, status) ← runBash cwd command timeout cancelled update shellPath shellCommandPrefix
  let output := if result.output.isEmpty && (status.isEmpty || status.startsWith "Command exited")
    then "(no output)" else result.output
  let output := if status.isEmpty then output else
    if output.isEmpty then status else output ++ "\n\n" ++ status
  return (text output, !status.isEmpty)

end LeanPi.Tools