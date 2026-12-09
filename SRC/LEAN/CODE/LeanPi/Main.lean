import CODE.LeanPi.InteractiveFixture
import CODE.LeanPi.InteractiveProvider
import CODE.LeanPi.OAuth
import CODE.LeanPi.JsonMode
import CODE.LeanPi.Rpc
import CODE.LeanPi.Packages
import CODE.LeanPi.Extensions


open LeanPi

private def interactive (opts : AgentPrint.Args) (extensions : Array Extension) : IO UInt32 := do
  if (← IO.getEnv "LEANPI_TEST_TUI") == some "1" then
    Interactive.run (← Interactive.fixtureAgent)
  else
    Interactive.run (← Interactive.providerAgent opts extensions) (opts.resume && opts.session.isNone)
      (String.intercalate " " opts.text) opts.theme

/-- `leanpi --update` and `leanpi update`: run `scripts/update.sh` from the checkout this binary
was built in, `<checkout>/SRC/LEAN/.lake/build/bin/leanpi`. -/
private def selfUpdate : IO UInt32 := do
  let exe ← IO.FS.realPath (← IO.appPath)
  let some project := exe.parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
    | IO.eprintln s!"Cannot update: {exe} is not in a LeanPi checkout"; return 1
  let root := project / ".." / ".."
  let script := root / "scripts" / "update.sh"
  unless ← script.pathExists do
    IO.eprintln s!"Cannot update: {exe} is not in a LeanPi checkout (no {script})"
    return 1
  (← IO.Process.spawn { cmd := "/bin/sh", args := #[script.toString], cwd := root }).wait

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
  if args == ["--update"] || args == ["update"] then
    return ← selfUpdate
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
