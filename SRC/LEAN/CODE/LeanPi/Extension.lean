import CODE.LeanPi.Types
import CODE.LeanPi.Guard
import CODE.LeanPi.Tui.Renderer

namespace LeanPi

namespace Extension
open System

structure Tool where
  declaration : ToolDeclaration
  /-- Run the tool. The `Permit` shows that the guards allowed this call. Call `Tool.invoke`,
  which also checks that the permitted call is a call of this tool, not this field. -/
  run : FilePath → (call : ToolCall) → Guard.Permit call → BaseIO Bool →
    (String → IO Unit) → Option String → Option String → IO (Array ContentBlock × Bool)

/-- Run `tool` for `call`. A `Permit` names the call, not the tool, so this first checks
that `call` is a call of this tool. -/
def Tool.invoke (tool : Tool) (cwd : FilePath) (call : ToolCall) (permit : Guard.Permit call)
    (cancelled : BaseIO Bool) (update : String → IO Unit)
    (shellPath shellCommandPrefix : Option String) : IO (Array ContentBlock × Bool) := do
  unless tool.declaration.name == call.name do
    throw (IO.userError s!"Tool {tool.declaration.name} cannot run a {call.name} call")
  tool.run cwd call permit cancelled update shellPath shellCommandPrefix

structure CommandContext where
  showMessage : String → IO Unit
  submitPrompt : String → IO Unit
  setStatus : String → Option String → IO Unit := fun _ _ => pure ()

/-- The TUI supplies these values to a pure editor-row renderer. -/
structure EditorSnapshot where
  modelId : String := ""
  modelName : String := ""
  provider : String := ""
  reasoning : Bool := false
  thinking : String := "off"
  cwd : FilePath
  sessionId : String := ""
  sessionName : String := ""
  usage : Usage := {}
  contextTokens : Option Nat := none
  contextWindow : Nat := 0
  contextApproximate : Bool := false
  autoCompact : Bool := true
  subscription : Bool := false
  running : Bool := false
  statuses : Array (String × String) := #[]
  columns : Nat
  palette : Tui.Palette

structure EditorRows where
  above : Array String := #[]
  below : Array String := #[]
  deriving BEq

abbrev EditorRenderer := EditorSnapshot → EditorRows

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
  /-- Prepare a pure renderer outside frame drawing. The flag requests a refresh after a
  write, edit, or completed turn. Returning `none` leaves the built-in footer active. -/
  prepareEditor : System.FilePath → Bool → IO (Option Extension.EditorRenderer) := fun _ _ => pure none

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

def runCommand (command : Command) (args : String) (showMessage : String → IO Unit)
    (setStatus : String → Option String → IO Unit := fun _ _ => pure ()) :
    IO (Option String) := do
  let prompt ← IO.mkRef none
  command.run args {
    showMessage, setStatus
    submitPrompt := fun text => do
      -- shortcut: one prompt per command invocation, extend with queueing if commands need batches.
      if (← prompt.get).isSome then throw (IO.userError "An extension command can submit one prompt")
      prompt.set (some text) }
  prompt.get

private def runHook (extension : Extension) (event : String) (fallback : α) (hook : IO α) : IO α :=
  try hook catch error => do
    let _ ← (IO.eprintln s!"Extension {extension.name} {event}: {error}").toBaseIO
    return fallback

def startSession (extensions : Array Extension) (cwd : System.FilePath)
    (path : Option System.FilePath) (reason : SessionStartReason) : IO Unit := do
  for extension in extensions do
    runHook extension "session_start" () (extension.sessionStart { cwd, path, reason })

def rewrite (extensions : Array Extension) (text : String) : IO String :=
  extensions.foldlM (init := text) fun text extension =>
    runHook extension "input" text (extension.input text)

def afterToolCall (extensions : Array Extension) (call : ToolCall) (result : ToolResultMessage) :
    IO ToolResultMessage :=
  extensions.foldlM (init := result) fun result extension => do
    if let some (content, isError) ← runHook extension "tool_result" none (extension.toolResult call result) then
      return { result with content, isError }
    return result

def endAgent (extensions : Array Extension) (messages : Array Message) : IO Unit := do
  for extension in extensions do
    runHook extension "agent_end" () (extension.agentEnd messages)

end Extension
end LeanPi
