import Lean.Data.Json
import Std.Time.DateTime.Timestamp

namespace LeanPi
open Lean

def nowMs : IO Nat := do
  return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

structure TextContent where
  text : String
  textSignature : Option String := none
  deriving FromJson, ToJson, BEq, Inhabited

structure ImageContent where
  data : String
  mimeType : String
  deriving FromJson, ToJson, BEq

structure ThinkingContent where
  thinking : String
  thinkingSignature : Option String := none
  redacted : Option Bool := none
  deriving FromJson, ToJson, BEq

structure ToolCall where
  id : String
  name : String
  arguments : Json
  thoughtSignature : Option String := none
  «namespace» : Option String := none
  deriving FromJson, ToJson, BEq

inductive ContentBlock where
  | text (block : TextContent)
  | image (block : ImageContent)
  | thinking (block : ThinkingContent)
  | toolCall (block : ToolCall)
  deriving BEq, Inhabited

private def tagged [ToJson α] (key tag : String) (value : α) : Json :=
  (toJson value).setObjVal! key (toJson tag)

instance : ToJson ContentBlock where
  toJson
    | .text block => tagged "type" "text" block
    | .image block => tagged "type" "image" block
    | .thinking block => tagged "type" "thinking" block
    | .toolCall block => tagged "type" "toolCall" block

instance : FromJson ContentBlock where
  fromJson? json := do
    let kind ← json.getObjValAs? String "type"
    match kind with
    | "text" => return .text (← fromJson? json)
    | "image" => return .image (← fromJson? json)
    | "thinking" => return .thinking (← fromJson? json)
    | "toolCall" => return .toolCall (← fromJson? json)
    | _ => throw "Unknown content block type"

structure Cost where
  input : Float := 0
  output : Float := 0
  cacheRead : Float := 0
  cacheWrite : Float := 0
  total : Float := 0
  totalFromProvider : Option Bool := none
  deriving FromJson, ToJson, BEq, Inhabited

structure Usage where
  input : Nat := 0
  output : Nat := 0
  cacheRead : Nat := 0
  cacheWrite : Nat := 0
  cacheWrite1h : Option Nat := none
  reasoning : Option Nat := none
  totalTokens : Nat := 0
  cost : Cost := {}
  deriving FromJson, ToJson, BEq, Inhabited

def Usage.contextTokens (usage : Usage) : Nat :=
  if usage.totalTokens > 0 then usage.totalTokens
  else usage.input + usage.output + usage.cacheRead + usage.cacheWrite

inductive StopReason where
  | pending | stop | length | toolUse | error | aborted | deferred
  deriving FromJson, ToJson, BEq, Inhabited

inductive TextOrBlocks where
  | text (value : String)
  | blocks (value : Array ContentBlock)
  deriving BEq

instance : FromJson TextOrBlocks where
  fromJson?
    | .str value => .ok (.text value)
    | other => .blocks <$> fromJson? other

instance : ToJson TextOrBlocks where
  toJson
    | .text value => toJson value
    | .blocks value => toJson value

structure SystemMessage where
  content : TextOrBlocks
  sections : Option Json := none
  toolsAdded : Option (Array Json) := none
  toolsRemoved : Option (Array Json) := none
  timestamp : Nat
  deriving FromJson, ToJson, BEq

structure UserMessage where
  content : TextOrBlocks
  timestamp : Nat
  deriving FromJson, ToJson, BEq

structure DeferredHandle where
  provider : String
  modelId : String
  api : String
  id : String
  expiresAt : Option Nat := none
  pollAfterMs : Option Nat := none
  data : Option Json := none
  deriving FromJson, ToJson, BEq

structure AssistantMessage where
  content : Array ContentBlock := #[]
  api : String
  provider : String
  model : String
  responseModel : Option String := none
  responseId : Option String := none
  providerThinkingLevel : Option String := none
  thinkingLevel : Option String := none
  diagnostics : Option (Array Json) := none
  usage : Usage := {}
  stopReason : StopReason := .pending
  deferred : Option DeferredHandle := none
  errorMessage : Option String := none
  rawStopReason : Option String := none
  endTurn : Option Bool := none
  timestamp : Nat
  deriving FromJson, ToJson, BEq

structure NestedToolCallRecord where
  id : String
  name : String
  arguments : Option Json := none
  argumentsBytes : Option Nat := none
  status : String
  durationMs : Option Nat := none
  error : Option String := none
  deriving FromJson, ToJson, BEq

structure NestedToolCalls where
  calls : Array NestedToolCallRecord
  complete : Bool
  deriving FromJson, ToJson, BEq

structure ToolResultMessage where
  toolCallId : String
  toolName : String
  content : Array ContentBlock
  details : Option Json := none
  usage : Option Usage := none
  nestedCalls : Option NestedToolCalls := none
  isError : Bool
  durationMs : Option Float := none
  timestamp : Nat
  deriving FromJson, ToJson, BEq

structure BashExecutionMessage where
  command : String
  output : String
  exitCode : Option Int := none
  cancelled : Bool
  truncated : Bool
  fullOutputPath : Option String := none
  excludeFromContext : Option Bool := none
  timestamp : Nat
  deriving FromJson, ToJson, BEq

def BashExecutionMessage.contextText (message : BashExecutionMessage) : String :=
  let output := if message.output.isEmpty then "(no output)" else
    "```\n" ++ message.output ++ "\n```"
  let status := if message.cancelled then "\n\n(command cancelled)" else
    (message.exitCode.filter (· != 0)).map (fun code => s!"\n\nCommand exited with code {code}") |>.getD ""
  let truncated := if message.truncated then
    message.fullOutputPath.map (fun path => s!"\n\n[Output truncated. Full output: {path}]") |>.getD ""
    else ""
  s!"Ran `{message.command}`\n{output}{status}{truncated}"

structure CustomMessage where
  customType : String
  content : TextOrBlocks
  display : Bool
  details : Option Json := none
  timestamp : Nat
  deriving FromJson, ToJson, BEq

structure BranchSummaryMessage where
  summary : String
  fromId : Json
  timestamp : Nat
  deriving FromJson, ToJson, BEq

structure CompactionSummaryMessage where
  summary : String
  tokensBefore : Nat
  timestamp : Nat
  usage : Option Usage := none
  deriving FromJson, ToJson, BEq

inductive Message where
  | system (message : SystemMessage)
  | user (message : UserMessage)
  | assistant (message : AssistantMessage)
  | toolResult (message : ToolResultMessage)
  | bashExecution (message : BashExecutionMessage)
  | custom (message : CustomMessage)
  | branchSummary (message : BranchSummaryMessage)
  | compactionSummary (message : CompactionSummaryMessage)
  | other (message : Json)
  deriving BEq

instance : ToJson Message where
  toJson
    | .system m => tagged "role" "system" m
    | .user m => tagged "role" "user" m
    | .assistant m => tagged "role" "assistant" m
    | .toolResult m => tagged "role" "toolResult" m
    | .bashExecution m => tagged "role" "bashExecution" m
    | .custom m => tagged "role" "custom" m
    | .branchSummary m => tagged "role" "branchSummary" m
    | .compactionSummary m => tagged "role" "compactionSummary" m
    | .other m => m

instance : FromJson Message where
  fromJson? json := do
    let role ← json.getObjValAs? String "role"
    match role with
    | "system" => return .system (← fromJson? json)
    | "user" => return .user (← fromJson? json)
    | "assistant" => return .assistant (← fromJson? json)
    | "toolResult" => return .toolResult (← fromJson? json)
    | "bashExecution" => return .bashExecution (← fromJson? json)
    | "custom" => return .custom (← fromJson? json)
    | "branchSummary" => return .branchSummary (← fromJson? json)
    | "compactionSummary" => return .compactionSummary (← fromJson? json)
    | _ => return .other json

inductive AgentEvent where
  | start (partialMessage : AssistantMessage)
  | textStart (contentIndex : Nat) (partialMessage : AssistantMessage)
  | textDelta (contentIndex : Nat) (delta : String) (partialMessage : AssistantMessage)
  | textEnd (contentIndex : Nat) (content : String) (partialMessage : AssistantMessage)
  | thinkingStart (contentIndex : Nat) (partialMessage : AssistantMessage)
  | thinkingDelta (contentIndex : Nat) (delta : String) (partialMessage : AssistantMessage)
  | thinkingEnd (contentIndex : Nat) (content : String) (partialMessage : AssistantMessage)
  | toolCallStart (contentIndex : Nat) (partialMessage : AssistantMessage)
  | toolCallDelta (contentIndex : Nat) (delta : String) (partialMessage : AssistantMessage)
  | toolCallEnd (contentIndex : Nat) (toolCall : ToolCall) (partialMessage : AssistantMessage)
  | done (message : AssistantMessage)
  | error (message : AssistantMessage)
  | agentStart
  | agentEnd (messages : Array Message)
  | turnStart
  | turnEnd (message : AssistantMessage) (toolResults : Array ToolResultMessage)
  | messageStart (message : Message)
  | messageEnd (message : Message)
  | toolExecutionStart (call : ToolCall)
  | toolExecutionUpdate (call : ToolCall) (delta : String)
  | toolExecutionEnd (call : ToolCall) (result : ToolResultMessage)

structure ToolDeclaration where
  name : String
  description : String
  parameters : Json
  deriving FromJson, ToJson, BEq

structure ModelRequest where
  model : String
  systemPrompt : String
  messages : Array Message
  tools : Array ToolDeclaration := #[]
  thinking : Option String := none
  adaptiveThinking : Bool := false
  maxTokens : Option Nat := none
  providerName : Option String := none
  baseUrl : Option String := none
  apiKey : Option String := none
  headers : Array (String × String) := #[]

structure Provider where
  stream : (prompt : String) → (emit : AgentEvent → IO Unit) →
    (cancelled : BaseIO Bool) → IO Unit
  streamContext : Option (ModelRequest → (AgentEvent → IO Unit) → BaseIO Bool → IO Unit) := none

def ContentBlock.texts (blocks : Array ContentBlock) : String :=
  String.intercalate "\n" (blocks.toList.filterMap fun
    | .text block => some block.text
    | _ => none)

def TextOrBlocks.textValue : TextOrBlocks → String
  | .text value => value
  | .blocks value => ContentBlock.texts value

def TextOrBlocks.toBlocks : TextOrBlocks → Array ContentBlock
  | .text value => #[.text { text := value }]
  | .blocks value => value

def ToolCall.wireId (call : ToolCall) : String :=
  (call.id.splitOn "|").head!

end LeanPi
