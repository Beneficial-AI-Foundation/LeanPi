import LeanPi.Providers.OpenAICodex
import LeanPi.Terminal
import Std.Sync.Mutex

open LeanPi

private def printPrompt (prompt : String) : IO UInt32 := do
  let cancelled ← Std.Mutex.new false
  let onKey (key : Terminal.Key) : IO Unit := do
    if key == .escape || key == .control 3 then cancelled.atomically (set true)
  Terminal.withKeys onKey do
    let stdout ← IO.getStdout
    let stderr ← IO.getStderr
    let wrote ← IO.mkRef false
    let exitCode ← IO.mkRef (0 : UInt32)
    let isCancelled : BaseIO Bool := do
      return (← Terminal.interrupted) || (← cancelled.atomically get)
    OpenAICodex.provider.stream prompt (fun event => do
      match event with
      | .textDelta _ delta _ =>
        stdout.putStr delta
        stdout.flush
        wrote.set true
      | .error message =>
        exitCode.set (if message.stopReason == .aborted then 130 else 1)
        stderr.putStrLn (message.errorMessage.getD "Codex request failed")
      | _ => pure ()) isCancelled
    if ← wrote.get then stdout.putStrLn ""
    exitCode.get

def main : List String → IO UInt32
  | ["-p", prompt] => printPrompt prompt
  | _ => do
    (← IO.getStderr).putStrLn "Usage: leanpi -p \"<prompt>\""
    return 2
