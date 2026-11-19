import LeanPi.InteractiveFixture
import LeanPi.InteractiveProvider
import LeanPi.OAuth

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
          (String.intercalate " " opts.text) opts.theme
    catch error =>
      (← IO.getStderr).putStrLn error.toString
      return 1

private def authCommand (login : Bool) : IO UInt32 := do
  try
    if login then OAuth.login else OAuth.logout
    IO.println (if login then "Signed in to OpenAI Codex" else "Signed out of OpenAI Codex")
    return 0
  catch e =>
    (← IO.getStderr).putStrLn e.toString
    return 1

def main (args : List String) : IO UInt32 := do
  if args == ["--login", "openai-codex"] then authCommand true
  else if args == ["--logout", "openai-codex"] then authCommand false
  else if args.contains "-p" || args.contains "--print" then
    AgentPrint.run args
  else interactive args
