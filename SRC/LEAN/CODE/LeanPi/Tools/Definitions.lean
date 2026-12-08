import CODE.LeanPi.Types
import CODE.LeanPi.Guard

namespace LeanPi.Tools
open Lean

def maxLines : Nat := 2000
def maxBytes : Nat := 50 * 1024

def defaultNames : Array String := #["read", "bash", "edit", "write"]

private def field (kind desc : String) : Json :=
  Json.mkObj [("type", toJson kind), ("description", toJson desc)]

private def object (properties : List (String × Json)) (required : List String) : Json :=
  Json.mkObj [("type", toJson "object"), ("properties", Json.mkObj properties),
    ("required", toJson required)]

private def pathArg (action : String) :=
  ("path", field "string" s!"Path to the file to {action} (relative or absolute)")

def declaration (name : String) : Option ToolDeclaration :=
  match name with
  | "read" => some {
      name
      description := "Read the contents of a file. Supports text files and images (jpg, png, gif, webp, bmp). Images are sent as attachments. For text files, output is truncated to 2000 lines or 50KB (whichever is hit first). Use offset/limit for large files. When you need the full file, continue with offset until complete."
      parameters := object [pathArg "read",
        ("offset", field "number" "Line number to start reading from (1-indexed)"),
        ("limit", field "number" "Maximum number of lines to read")] ["path"] }
  | "write" => some {
      name
      description := "Write content to a file. Creates the file if it doesn't exist, overwrites if it does. Automatically creates parent directories."
      parameters := object [pathArg "write", ("content", field "string" "Content to write to the file")] ["path", "content"] }
  | "edit" => some {
      name
      description := "Edit a single file using exact text replacement. Every edits[].oldText must match a unique, non-overlapping region of the original file. If two changes affect the same block or nearby lines, merge them into one edit instead of emitting overlapping edits. Do not include large unchanged regions just to connect distant changes."
      parameters := object [pathArg "edit", ("edits",
        (field "array" "One or more targeted replacements. Each edit is matched against the original file, not incrementally. Do not include overlapping or nested edits. If two changes touch the same block or nearby lines, merge them into one edit instead.").setObjVal! "items"
          (object [("oldText", field "string" "Exact text for one targeted replacement. It must be unique in the original file and must not overlap with any other edits[].oldText in the same call."),
            ("newText", field "string" "Replacement text for this targeted edit.")] ["oldText", "newText"]))] ["path", "edits"] }
  | "bash" => some {
      name
      description := "Execute a bash command in the current working directory. Returns stdout and stderr. Output is truncated to last 2000 lines or 50KB (whichever is hit first). If truncated, full output is saved to a temp file. Optionally provide a timeout in seconds."
      parameters := object [("command", field "string" "Shell command to execute"),
        ("timeout", field "number" "Timeout in seconds (optional, no default timeout)")] ["command"] }
  | _ => none

def snippet : String → String
  | "read" => "Read file contents"
  | "bash" => "Execute bash commands (ls, grep, find, etc.)"
  | "edit" => "Make precise file edits with exact text replacement, including multiple disjoint edits in one call"
  | "write" => "Create or overwrite files"
  | _ => ""

def guidelines : String → List String
  | "read" => ["Use read to examine files instead of cat or sed."]
  | "bash" => ["You can inspect PI_* environment variables for current model and session details."]
  | "edit" => ["Use edit for targeted changes. Batch changes to one file in a single call.",
    "Each edits[].oldText must exactly and uniquely match the original file. Keep matches short and non-overlapping; merge nearby changes without including large unchanged regions."]
  | "write" => ["Use write only for new files or complete rewrites."]
  | _ => []

def argument [FromJson α] (call : ToolCall) (key : String) : IO α :=
  match call.arguments.getObjValAs? α key with
  | .ok value => pure value
  | .error _ => throw (IO.userError s!"Validation failed for tool \"{call.name}\": invalid or missing {key}")

def optionalArgument [FromJson α] (call : ToolCall) (key : String) : IO (Option α) :=
  if (call.arguments.getObjVal? key).isOk then some <$> argument call key else pure none

/-- Fail unless `call` is a call of the tool `name`. A `Permit` names the call, not the tool,
so each runner checks that the permitted call is its own. -/
def requireTool (call : ToolCall) (name : String) : IO Unit :=
  unless call.name == name do
    throw (IO.userError s!"Tool {name} cannot run a {call.name} call")

def text (value : String) : Array ContentBlock :=
  #[.text { text := value }]

def checkAbort (cancelled : BaseIO Bool) : IO Unit := do
  if ← cancelled then throw (IO.userError "Operation aborted")

def formatSize (bytes : Nat) : String :=
  if bytes < 1024 then s!"{bytes}B" else
    let (unit, divisor) := if bytes < 1024 * 1024 then ("KB", 1024) else ("MB", 1024 * 1024)
    let tenths := (bytes * 10 + divisor / 2) / divisor
    s!"{tenths / 10}.{tenths % 10}{unit}"

end LeanPi.Tools
