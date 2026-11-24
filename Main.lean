import LeanPi.InteractiveFixture
import LeanPi.InteractiveProvider
import LeanPi.OAuth
import LeanPi.JsonMode
import LeanPi.Rpc
import LeanPi.Packages
import LeanPi.Extensions
import LeanPi.Verified

open LeanPi

private def interactive (opts : AgentPrint.Args) (extensions : Array Extension) : IO UInt32 := do
  if (← IO.getEnv "LEANPI_TEST_TUI") == some "1" then
    Interactive.run (← Interactive.fixtureAgent)
  else
    Interactive.run (← Interactive.providerAgent opts extensions) (opts.resume && opts.session.isNone)
      (String.intercalate " " opts.text) opts.theme

private def authCommand (login : Bool) (provider : String) : IO UInt32 := do
  try
    if login then OAuth.login provider else OAuth.logout provider
    let action := if login then "Signed in to" else "Signed out of"
    IO.println s!"{action} {OAuth.displayName provider}"
    return 0
  catch e =>
    (← IO.getStderr).putStrLn e.toString
    return 1

def main (args : List String) : IO UInt32 := do
  if let [flag, provider] := args then
    if ["--login", "--logout"].contains flag && OAuth.isProvider provider then
      return ← authCommand (flag == "--login") provider
  if Packages.isCommand args then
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
