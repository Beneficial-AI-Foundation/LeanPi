import LeanPi.Types

namespace LeanPi

namespace Extension
open System

structure Tool where
  declaration : ToolDeclaration
  run : FilePath → ToolCall → BaseIO Bool → (String → IO Unit) →
    Option String → Option String → IO (Array ContentBlock × Bool)

structure CommandContext where
  showMessage : String → IO Unit
  submitPrompt : String → IO Unit

structure Command where
  name : String
  description : String
  run : String → CommandContext → IO Unit

inductive SessionStartReason where
  | startup | reload | new | resume | fork
  deriving BEq

structure SessionStart where
  cwd : FilePath
  path : Option FilePath
  reason : SessionStartReason

end Extension

/-- Extensions are registered at build time in `LeanPi.Extensions.all`. -/
structure Extension where
  name : String
  tools : Array Extension.Tool := #[]
  commands : Array Extension.Command := #[]
  sessionStart : Extension.SessionStart → IO Unit := fun _ => pure ()
  input : String → IO String := pure
  toolCall : ToolCall → IO (Option String) := fun _ => pure none
  toolResult : ToolCall → ToolResultMessage → IO (Option (Array ContentBlock × Bool)) :=
    fun _ _ => pure none
  agentEnd : Array Message → IO Unit := fun _ => pure ()

namespace Extension

def declarations (extensions : Array Extension) (builtins : Array ToolDeclaration) : Array ToolDeclaration :=
  extensions.foldl (init := builtins) fun declarations extension =>
    extension.tools.foldl (init := declarations) fun declarations tool =>
      if let some i := declarations.findIdx? (·.name == tool.declaration.name) then
        declarations.set! i tool.declaration
      else declarations.push tool.declaration

def commandsFor (extensions : Array Extension) : Array Command :=
  extensions.foldl (init := #[]) fun commands extension =>
    extension.commands.foldl (init := commands) fun commands command =>
      if commands.any (·.name == command.name) then commands else commands.push command

def findCommand (commands : Array Command) (text : String) : Option (Command × String) := do
  if !text.startsWith "/" then none else do
    let command := (text.takeWhile (! ·.isWhitespace)).toString
    let handler ← commands.find? (·.name == (command.drop 1).toString)
    return (handler, (text.drop command.length).trimAscii.toString)

def runCommand (command : Command) (args : String) (showMessage : String → IO Unit) :
    IO (Option String) := do
  let prompt ← IO.mkRef none
  command.run args {
    showMessage
    submitPrompt := fun text => do
      -- shortcut: one prompt per command invocation, extend with queueing if commands need batches.
      if (← prompt.get).isSome then throw (IO.userError "An extension command can submit one prompt")
      prompt.set (some text) }
  prompt.get

def startSession (extensions : Array Extension) (cwd : System.FilePath)
    (path : Option System.FilePath) (reason : SessionStartReason) : IO Unit := do
  for extension in extensions do extension.sessionStart { cwd, path, reason }

def rewrite (extensions : Array Extension) (text : String) : IO String :=
  extensions.foldlM (init := text) fun text extension => extension.input text

end Extension
end LeanPi
