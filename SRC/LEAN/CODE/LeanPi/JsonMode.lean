import CODE.LeanPi.RpcSession

namespace LeanPi.JsonMode
open Lean System

private def inputWhitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 <= n && n <= 13) || (0x2000 <= n && n <= 0x200a) ||
    [0x20, 0xa0, 0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000, 0xfeff].contains n

private def prompts (args : List String) : IO (List (String × Array ImageContent)) := do
  let stdin ← IO.getStdin
  let input ← if ← stdin.isTty then pure "" else do
    pure ((← stdin.readToEnd).dropWhile inputWhitespace |>.dropEndWhile inputWhitespace).toString
  let (files, messages) := args.partition (·.startsWith "@")
  let cwd ← IO.currentDir
  let mut fileText := ""
  let mut images := #[]
  for file in files do
    let path ← Tools.resolvePath cwd file
    let (_, bytes) ← FileIO.readRegular path.toString
    unless bytes.isEmpty do
      if let some image := Tools.imageAttachment? bytes then
        fileText := fileText ++ s!"<file name=\"{path}\"></file>\n"
        images := images.push image
      else
        let content := (String.fromUTF8Lossy bytes).dropPrefix (String.singleton (Char.ofNat 0xfeff))
        fileText := fileText ++ s!"<file name=\"{path}\">\n{content}\n</file>\n"
  let initial := input ++ fileText ++ messages.headD ""
  let first := if initial.isEmpty then [] else [(initial, images)]
  return first ++ (messages.drop 1).map (·, #[])

def run (opts : AgentPrint.Args) (extensions : Array Extension := #[]) : IO UInt32 := do
  let rt ← Rpc.Runtime.openSession opts (← output) extensions
  rt.emit (← rt.snapshot).saved.header
  Terminal.withKeys (fun key => do
    if key == .escape || key == .control 3 then rt.abort) do
    for (text, images) in ← prompts opts.text do
      if ← rt.interrupted then break
      let prompt ← match rt.command text with
        | none => pure (some text)
        | some (command, args) => Extension.runCommand command args rt.showExtensionMessage
      let some prompt := prompt | continue
      rt.preflight
      discard (rt.queues.apply .start)
      rt.submit (← rt.userMessage prompt images)
    Terminal.exitCode

end LeanPi.JsonMode
