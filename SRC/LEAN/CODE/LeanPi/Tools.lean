import CODE.LeanPi.Tools.Bash
import CODE.LeanPi.Tools.Edit

namespace LeanPi.Tools

/-- Run a built-in tool. The `Permit` shows that the guards allowed this call. -/
def run (cwd : System.FilePath) (call : ToolCall) (permit : Guard.Permit call)
    (cancelled : BaseIO Bool) (update : String → IO Unit)
    (shellPath shellCommandPrefix : Option String := none) : IO (Array ContentBlock × Bool) := do
  match call.name with
  | "read" => return (← read cwd call permit cancelled, false)
  | "edit" => return (← edit cwd call permit cancelled, false)
  | "write" => return (← write cwd call permit cancelled, false)
  | "bash" => bash cwd call permit cancelled update shellPath shellCommandPrefix
  | _ => throw (IO.userError s!"Tool {call.name} not found")

end LeanPi.Tools
