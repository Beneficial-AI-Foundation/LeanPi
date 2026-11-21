import LeanPi.RpcSession

namespace LeanPi.JsonMode
open Lean

def run (opts : AgentPrint.Args) (extensions : Array Extension := #[]) : IO UInt32 := do
  let rt ← Rpc.Runtime.openSession opts (← output) extensions
  rt.emit (← rt.snapshot).saved.header
  Terminal.withKeys (fun key => do
    if key == .escape || key == .control 3 then rt.abort) do
    for text in opts.text do
      let prompt ← match rt.command text with
        | none => pure (some text)
        | some (command, args) => Extension.runCommand command args rt.showExtensionMessage
      let some prompt := prompt | continue
      rt.preflight
      rt.busy.set true
      rt.submit (← rt.userMessage prompt #[])
      if (← rt.cancelled.get) || (← Terminal.interrupted) then break
  return 0

end LeanPi.JsonMode
