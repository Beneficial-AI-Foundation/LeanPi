import LeanPi.AgentPrint
import LeanPi.Providers.OpenAICodex
import LeanPi.InteractiveFixture
import LeanPi.InteractiveProvider
import LeanPi.Terminal
import Std.Sync.Mutex

open LeanPi

private def interactive : IO UInt32 := do
  try
    let agent ← if (← IO.getEnv "LEANPI_TEST_TUI") == some "1" then
      Interactive.fixtureAgent
    else Interactive.providerAgent OpenAICodex.provider ("openai-codex/" ++ OpenAICodex.model)
    Interactive.run agent
  catch e =>
    (← IO.getStderr).putStrLn e.toString
    return 1

def main (args : List String) : IO UInt32 := do
  if args.contains "-p" || args.contains "--print" then
    AgentPrint.run args
  else if args.isEmpty then
    interactive
  else
    (← IO.getStderr).putStrLn "Usage: leanpi [-p \"<prompt>\"]"
    return 2
