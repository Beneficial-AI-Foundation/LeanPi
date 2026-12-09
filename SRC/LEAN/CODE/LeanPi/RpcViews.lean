import CODE.LeanPi.RpcSession

namespace LeanPi.Rpc
open Lean System Interactive Provider.Http

def field [ToJson α] (key : String) (value : α) : String × Json := (key, toJson value)

def optional [ToJson α] (key : String) (value : Option α) : List (String × Json) :=
  value.toList.map (field key)

private def rates (cost : Cost) : List (String × Json) :=
  [("input", JsonMode.floatJson cost.input), ("output", JsonMode.floatJson cost.output),
    ("cacheRead", JsonMode.floatJson cost.cacheRead), ("cacheWrite", JsonMode.floatJson cost.cacheWrite)]

def modelJson (model : Model) : Json :=
  let baseUrl := model.baseUrl.getD (match model.api with
    | "openai-codex-responses" => "https://chatgpt.com/backend-api"
    | "anthropic-messages" => "https://api.anthropic.com"
    | _ => "https://api.openai.com/v1")
  let tier := model.tiers.map fun (threshold, cost) =>
    Json.mkObj (field "inputTokensAbove" threshold :: rates cost)
  let cost := Json.mkObj (rates (model.rates.getD {}) ++ if tier.isEmpty then [] else [field "tiers" tier])
  let thinking := if model.thinkingMap.isEmpty then [] else
    [("thinkingLevelMap", Json.mkObj (model.thinkingMap.toList.map fun (level, value) => field level value))]
  Json.mkObj ([field "id" model.id, field "name" (if model.name.isEmpty then model.id else model.name),
    field "provider" model.provider, field "api" model.api, field "baseUrl" baseUrl,
    field "reasoning" model.reasoning, field "input" model.input, field "contextWindow" model.contextWindow,
    field "maxTokens" model.maxTokens, ("cost", cost)] ++ thinking ++ optional "compat" model.compat)

def modeName : LeanPi.Agent.QueueMode → String
  | .oneAtATime => "one-at-a-time"
  | .all => "all"

private def pathFields (saved : Session.State) : List (String × Json) :=
  [("sessionId", get saved.header "id")] ++ optional "sessionFile" (saved.path.map FilePath.toString)

def Runtime.stateJson (rt : Runtime) : IO Json := do
  let live ← rt.snapshot
  let messages ← IO.ofExcept (Session.messages live.saved)
  let (steering, followUp) ← rt.queues.pending
  let kernel ← rt.queues.read
  let (steeringMode, followUpMode) ← rt.modes.get
  let name := nameOf live.saved
  return Json.mkObj (pathFields live.saved ++ [
    ("model", modelJson live.model), field "thinkingLevel" live.thinking,
    field "isStreaming" kernel.busy, field "isCompacting" kernel.compacting,
    field "steeringMode" (modeName steeringMode), field "followUpMode" (modeName followUpMode),
    field "autoCompactionEnabled" (← rt.compactionEnabled live), field "messageCount" messages.size,
    field "pendingMessageCount" (steering.size + followUp.size)] ++
    (if name.isEmpty then [] else [field "sessionName" name]))

def sessionTree (entries : Array Json) : Array Json := Id.run do
  let mut labels : Std.HashMap String Json := {}
  for entry in entries do
    if str entry "type" == "label" then labels := labels.insert (str entry "targetId") entry
  let mut children : Std.HashMap String (Array Json) := {}
  let mut roots := #[]
  for entry in entries.reverse do
    let id := str entry "id"
    let label := labels[id]?.getD .null
    let labelFields := match (get label "label").getStr? with
      | .ok name => [field "label" name, ("labelTimestamp", get label "timestamp")]
      | .error _ => []
    let childrenHere := children[id]?.getD #[] |>.reverse
    let node := Json.mkObj ([("entry", entry), field "children" childrenHere] ++ labelFields)
    children := children.erase id
    if let .ok parent := (get entry "parentId").getStr? then
      children := children.insert parent ((children[parent]?.getD #[]).push node)
    else roots := roots.push node
  return roots.reverse

private def addUsage (a b : Usage) : Usage :=
  { input := a.input + b.input, output := a.output + b.output, cacheRead := a.cacheRead + b.cacheRead,
    cacheWrite := a.cacheWrite + b.cacheWrite, cost := { total := a.cost.total + b.cost.total } }

def Runtime.stats (rt : Runtime) : IO Json := do
  let live ← rt.snapshot
  let mut usage : Usage := {}
  let mut users := 0
  let mut assistants := 0
  let mut calls := 0
  let mut results := 0
  let mut messages := 0
  for entry in live.saved.entries do
    if ["compaction", "branch_summary", "usage"].contains (str entry "type") then
      if let .ok value := entry.getObjValAs? Usage "usage" then usage := addUsage usage value
    if str entry "type" == "message" then
      messages := messages + 1
      match fromJson? (α := Message) (get entry "message") with
      | .ok (.user _) => users := users + 1
      | .ok (.assistant message) =>
        assistants := assistants + 1
        calls := calls + (message.content.filter fun | .toolCall _ => true | _ => false).size
        usage := addUsage usage message.usage
      | .ok (.toolResult message) =>
        results := results + 1
        usage := addUsage usage (message.usage.getD {})
      | _ => pure ()
  let tokens := Json.mkObj [field "input" usage.input, field "output" usage.output,
    field "cacheRead" usage.cacheRead, field "cacheWrite" usage.cacheWrite,
    field "total" (usage.input + usage.output + usage.cacheRead + usage.cacheWrite)]
  let active := (Session.activeEntries live.saved).reverse
  let after := active.takeWhile (fun entry => str entry "type" != "compaction")
  let projected ← IO.ofExcept (Session.projected live.saved)
  let contextTokens := if after.length != active.length &&
      !(after.any fun entry => str (get entry "message") "role" == "assistant" &&
        nat (get (get entry "message") "usage") "totalTokens" > 0) then none
    else some (contextSize live.saved "" projected)
  let window := live.model.contextWindow
  let percent := contextTokens.map fun n => JsonMode.floatJson (n.toFloat / window.toFloat * 100)
  let context := Json.mkObj [field "tokens" contextTokens, field "contextWindow" window, field "percent" percent]
  return Json.mkObj (pathFields live.saved ++ [
    field "userMessages" users, field "assistantMessages" assistants, field "toolCalls" calls,
    field "toolResults" results, field "totalMessages" messages, ("tokens", tokens),
    ("cost", JsonMode.floatJson usage.cost.total)] ++ if window == 0 then [] else [("contextUsage", context)])

def lastText (messages : Array Message) : Option String := do
  let message ← messages.findRev? fun
    | .assistant m => m.stopReason != .aborted || !m.content.isEmpty
    | _ => false
  let .assistant assistant := message | none
  let value := String.join (assistant.content.toList.filterMap fun
    | .text block => some block.text
    | _ => none)
  some value.trimAscii.toString |>.filter (! ·.isEmpty)

private def escape (text : String) : String :=
  (((text.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

def exportHtml (live : LiveSession) (output : Option String) : IO Json := do
  let some sessionFile := live.saved.path | throw (IO.userError "Cannot export in-memory session to HTML")
  unless (← sessionFile.pathExists) && live.saved.entries.any (fun entry => str entry "type" == "message") do
    throw (IO.userError "Nothing to export yet - start a conversation first")
  let default := "pi-session-" ++ sessionFile.fileStem.getD "" ++ ".html"
  let path := output.filter (! ·.isEmpty) |>.getD default
  let path ← if path == "~" || path.startsWith "~/" then
    Tools.resolvePath "" path
    else pure (FilePath.mk path)
  -- Pi writes the destination unchecked; refuse to clobber the transcript itself or a non-file.
  if ← path.pathExists then
    let real ← IO.FS.realPath path
    if real == (← IO.FS.realPath sessionFile) then
      throw (IO.userError "Refusing to overwrite the session file with its HTML export")
    unless (← real.metadata).type == .file do
      throw (IO.userError s!"Export destination is not a regular file: {path}")
  let history ← IO.ofExcept (Session.projected live.saved true)
  let name := nameOf live.saved
  let title := escape (if name.isEmpty then "Pi session" else name)
  let body := history.toList.filterMap fun (_, message) =>
    let line := conversationLine message
    if line.isEmpty then none else some s!"<pre>{escape line}</pre>\n"
  IO.FS.writeFile path (s!"<!doctype html>\n<html lang=\"en\"><meta charset=\"utf-8\"><title>{title}</title>\n" ++
    "<style>body{font:1rem system-ui;margin:3rem auto;padding:0 1rem;max-width:72rem}pre{white-space:pre-wrap}</style>\n" ++
    s!"<h1>{title}</h1>\n" ++ String.join body ++ "</html>\n")
  return Json.mkObj [field "path" path.toString]

end LeanPi.Rpc
