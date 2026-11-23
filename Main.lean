import LeanPi.InteractiveFixture
import LeanPi.InteractiveProvider
import LeanPi.OAuth
import LeanPi.JsonMode
import LeanPi.Rpc
import LeanPi.Packages
import LeanPi.Extensions

open LeanPi

private def interactive (opts : AgentPrint.Args) (extensions : Array Extension) : IO UInt32 := do
  if (← IO.getEnv "LEANPI_TEST_TUI") == some "1" then
    Interactive.run (← Interactive.fixtureAgent)
  else
    Interactive.run (← Interactive.providerAgent opts extensions) (opts.resume && opts.session.isNone)
      (String.intercalate " " opts.text) opts.theme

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
  else if Packages.isCommand args then
    try Packages.run args catch error =>
      IO.eprintln error.toString
      return 1
  else
    match AgentPrint.arguments args {} with
    | .error error =>
      (← IO.getStderr).putStrLn error
      return 2
    | .ok opts =>
      try
        match opts.mode with
        | "text" => AgentPrint.run opts Extensions.all
        | "json" => JsonMode.run opts Extensions.all
        | "rpc" => Rpc.run opts Extensions.all
        | _ => interactive opts Extensions.all
      catch error =>
        (← IO.getStderr).putStrLn error.toString
        return 1
