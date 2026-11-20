import LeanPi.RpcSession

namespace LeanPi.JsonMode
open Lean

def run (opts : AgentPrint.Args) : IO UInt32 := do
  let rt ← Rpc.Runtime.openSession opts (← output)
  rt.emit (← rt.snapshot).saved.header
  Terminal.withKeys (fun key => do
    if key == .escape || key == .control 3 then rt.abort) do
    for prompt in opts.text do
      rt.preflight
      rt.busy.set true
      rt.submit (← Rpc.userMessage prompt #[])
      if (← rt.cancelled.get) || (← Terminal.interrupted) then break
  return 0

end LeanPi.JsonMode
