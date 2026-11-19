import LeanPi.Providers.OpenAICodex
import LeanPi.InteractiveFixture
import LeanPi.InteractiveProvider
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

private def interactive : IO UInt32 := do
  try
    let agent ← if (← IO.getEnv "LEANPI_TEST_TUI") == some "1" then
      Interactive.fixtureAgent
    else Interactive.providerAgent OpenAICodex.provider ("openai-codex/" ++ OpenAICodex.model)
    Interactive.run agent
  catch e =>
    (← IO.getStderr).putStrLn e.toString
    return 1

private def authCommand (login : Bool) : IO UInt32 := do
  try
    if login then OAuth.login else OAuth.logout
    IO.println (if login then "Signed in to OpenAI Codex" else "Signed out of OpenAI Codex")
    return 0
  catch e =>
    (← IO.getStderr).putStrLn e.toString
    return 1

def main : List String → IO UInt32
  | [] => interactive
  | ["-p", prompt] => printPrompt prompt
  | ["--login", "openai-codex"] | ["auth", "login", "openai-codex"] => authCommand true
  | ["--logout", "openai-codex"] | ["auth", "logout", "openai-codex"] => authCommand false
  | _ => do
    (← IO.getStderr).putStrLn "Usage: leanpi [-p \"<prompt>\" | --login openai-codex | --logout openai-codex]"
    return 2
