import LeanPi.InteractiveFixture
import LeanPi.InteractiveProvider

open LeanPi

private def interactive (args : List String) : IO UInt32 := do
  match AgentPrint.arguments args {} with
  | .error error =>
    (← IO.getStderr).putStrLn error
    return 2
  | .ok opts =>
    try
      if (← IO.getEnv "LEANPI_TEST_TUI") == some "1" then
        Interactive.run (← Interactive.fixtureAgent)
      else
        Interactive.run (← Interactive.providerAgent opts) (opts.resume && opts.session.isNone)
          (String.intercalate " " opts.text)
    catch error =>
      (← IO.getStderr).putStrLn error.toString
      return 1

def main (args : List String) : IO UInt32 := do
  if args.contains "-p" || args.contains "--print" then
    AgentPrint.run args
  else
    interactive args
