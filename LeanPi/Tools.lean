import LeanPi.Tools.Bash
import LeanPi.Tools.Edit

namespace LeanPi.Tools

def run (cwd : System.FilePath) (call : ToolCall) (cancelled : BaseIO Bool)
    (update : String → IO Unit) (shellPath shellCommandPrefix : Option String := none) :
    IO (Array ContentBlock × Bool) := do
  match call.name with
  | "read" => return (← read cwd call cancelled, false)
  | "edit" => return (← edit cwd call cancelled, false)
  | "write" => return (← write cwd call cancelled, false)
  | "bash" => bash cwd call cancelled update shellPath shellCommandPrefix
  | _ => throw (IO.userError s!"Tool {call.name} not found")

end LeanPi.Tools
