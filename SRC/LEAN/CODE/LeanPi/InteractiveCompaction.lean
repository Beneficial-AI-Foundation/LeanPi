import CODE.LeanPi.InteractiveModels
import CODE.LeanPi.Prompt
import CODE.LeanPi.Session

namespace LeanPi.Interactive
open Lean Provider.Http

private def visibleBlocks (blocks : Array ContentBlock) : String :=
  String.intercalate "\n" (blocks.toList.filterMap fun
    | .text b => some b.text
    | .toolCall call => some s!"{call.name} {call.arguments.compress}"
    | .image _ => some "[image]"
    | .thinking _ => none)

def conversationLine : Message → String
  | .user m => "User: " ++ visibleBlocks m.content.toBlocks
  | .assistant m => if replay m then "Assistant: " ++ visibleBlocks m.content else ""
  | .toolResult m => s!"Tool ({m.toolName}): " ++ visibleBlocks m.content
  | .bashExecution m => if m.excludeFromContext == some true then "" else s!"Bash: {m.command}\n{m.output}"
  | .branchSummary m => "Branch summary: " ++ m.summary
  | .compactionSummary m => m.summary
  | .custom m => visibleBlocks m.content.toBlocks
  | _ => ""

private def estimate (text : String) : Nat :=
  (text.utf8ByteSize + 3) / 4

def contextSize (session : Session.State) (systemPrompt : String) (projected : Array (Json × Message)) : Nat :=
  let uncompacted := ((Session.activeEntries session).reverse.takeWhile (fun entry =>
    str entry "type" != "compaction")).map (str · "id")
  projected.foldl (init := estimate systemPrompt) fun count (entry, message) =>
    match message with
    | .assistant m =>
      if replay m && m.usage.contextTokens > 0 && uncompacted.contains (str entry "id") then
        m.usage.contextTokens
      else count + estimate (conversationLine message)
    | _ => count + estimate (conversationLine message)

structure CompactionSettings where
  enabled : Bool := true
  reserveTokens : Nat := 16384
  keepRecentTokens : Nat := 20000

def compactionSettings (settings : Settings.Config) (model : Model) : CompactionSettings := Id.run do
  let mut result : CompactionSettings := {}
  let overrides := settings.compaction.map (fun v => get (get v "modelOverrides") model.fullId)
  for layer in settings.compaction ++ overrides do
    result := {
      enabled := (layer.getObjValAs? Bool "enabled").toOption.getD result.enabled
      reserveTokens := (layer.getObjValAs? Nat "reserveTokens").toOption.getD result.reserveTokens
      keepRecentTokens := (layer.getObjValAs? Nat "keepRecentTokens").toOption.getD result.keepRecentTokens }
  return result

private def canKeep : Message → Bool
  | .user _ | .bashExecution _ | .custom _ | .branchSummary _ => true
  | .assistant m => replay m
  | _ => false

private def cutPoint (entries : Array (Json × Message)) (budget : Nat) (manual : Bool) : Nat := Id.run do
  let valid := (List.range entries.size).filter (fun i => entries[i]?.any (canKeep ·.2))
  let first := valid.headD 0
  let last := valid.getLastD first
  let mut cut := first
  let mut count := 0
  for i in (List.range entries.size).reverse do
    count := count + (entries[i]?.map (estimate ∘ conversationLine ∘ Prod.snd)).getD 0
    if count >= budget then
      cut := (valid.find? (· >= i)).getD last
      break
  -- An explicit request can compact a short conversation whose full history fits the budget.
  return if manual && cut == first then last else cut

private def instructions : String :=
  "Summarize the supplied conversation for the assistant that will continue it. Preserve exact paths, " ++
  "function names, errors, user requirements, and unfinished work. Use sections for Goal, Constraints, " ++
  "Progress, Key Decisions, Next Steps, and Critical Context."

private def summarize (model : Model) (level prompt : String) (cancelled : BaseIO Bool) :
    IO (String × Usage) := do
  let system := "Summarize the conversation. Respond with only the summary."
  let available := model.contextWindow - estimate (system ++ prompt)
  if available == 0 then throw (IO.userError "Compaction input exceeds the model context window")
  let request ← model.request level system #[.user { content := .text prompt, timestamp := ← nowMs }]
  let result ← IO.mkRef (none : Option AssistantMessage)
  model.stream { request with maxTokens := some (min model.maxTokens available) } (fun event => do
    match event with
    | .done message | .error message => result.set (some message)
    | _ => pure ()) cancelled
  if ← cancelled then throw (IO.userError "Compaction aborted")
  let some message ← result.get | throw (IO.userError "Compaction returned no response")
  unless message.stopReason == .stop do
    throw (IO.userError (message.errorMessage.getD "Compaction did not return a complete summary"))
  let text := (ContentBlock.texts message.content).trimAscii.toString
  if text.isEmpty then throw (IO.userError "Compaction returned an empty summary")
  return (text, message.usage)

private def sumUsage (a b : Usage) : Usage :=
  {
    input := a.input + b.input, output := a.output + b.output, cacheRead := a.cacheRead + b.cacheRead
    cacheWrite := a.cacheWrite + b.cacheWrite, totalTokens := a.contextTokens + b.contextTokens
    cost := {
      input := a.cost.input + b.cost.input, output := a.cost.output + b.cost.output
      cacheRead := a.cost.cacheRead + b.cost.cacheRead, cacheWrite := a.cost.cacheWrite + b.cost.cacheWrite
      total := a.cost.total + b.cost.total } }

def compactSession (session : Session.State) (model : Model) (level : String) (settings : Settings.Config)
    (parts : List (String × String)) (focus : Option String) (cancelled : BaseIO Bool)
    (commit : Option (Json → IO Session.State) := none) :
    IO (Option (Session.State × CompactionSummaryMessage)) := do
  let projected ← IO.ofExcept (Session.projected session)
  let tokensBefore := contextSize session (Prompt.render parts) projected
  let config := compactionSettings settings model
  if focus.isNone && (!config.enabled || tokensBefore <= model.contextWindow - config.reserveTokens) then
    return none
  let previous := projected.find? fun (_, m) => match m with | .compactionSummary _ => true | _ => false
  let entries := projected.filter fun (_, m) =>
    match m with | .system _ | .compactionSummary _ => false | _ => !(conversationLine m).isEmpty
  let cut := cutPoint entries config.keepRecentTokens focus.isSome
  if cut == 0 then return none
  let some (kept, message) := entries[cut]? | return none
  let previousSummary := previous.map (conversationLine ·.2)
  let beforeCut := entries.extract 0 cut
  let split := match message with
    | .user _ | .bashExecution _ | .custom _ => none
    | _ => (List.range beforeCut.size).reverse.find? fun i =>
      match beforeCut[i]?.map Prod.snd with | some (.user _) => true | _ => false
  let history := beforeCut.extract 0 (split.getD cut)
  let focusLine := focus.filter (! ·.isEmpty) |>.map ("\n\nAdditional focus: " ++ ·) |>.getD ""
  let conversation (messages : Array (Json × Message)) :=
    "<conversation>\n" ++ String.intercalate "\n\n" (messages.toList.map (conversationLine ·.2)) ++ "\n</conversation>\n\n"
  let prior := previousSummary.map (fun text => "<previous-summary>\n" ++ text ++ "\n</previous-summary>\n\n") |>.getD ""
  let (historySummary, historyUsage) ← if history.isEmpty then pure (previousSummary.getD "", {})
    else summarize model level (conversation history ++ prior ++ instructions ++ focusLine) cancelled
  let (summary, usage) ← match split with
    | none => pure (historySummary, historyUsage)
    | some start => do
      let (checkpoint, usage) ← summarize model level
        (conversation (beforeCut.extract start cut) ++ "Summarize this prefix of the current turn. " ++
         "Preserve the original request, progress, and context needed to continue." ++ focusLine) cancelled
      let earlier := if historySummary.isEmpty then "" else historySummary ++ "\n\n"
      pure (earlier ++ "**Turn Context (split turn):**\n\n" ++ checkpoint, sumUsage historyUsage usage)
  let details := previous.map (fun (entry, _) => get entry "details") |>.getD .null
  let mut readFiles := (details.getObjValAs? (Array String) "readFiles").toOption.getD #[]
  let mut modifiedFiles := (details.getObjValAs? (Array String) "modifiedFiles").toOption.getD #[]
  for (_, m) in beforeCut do
    if let .assistant reply := m then
      for block in reply.content do
        if let .toolCall call := block then
          let path := str call.arguments "path"
          if !path.isEmpty then
            if call.name == "read" && !readFiles.contains path then readFiles := readFiles.push path
            if ["edit", "write"].contains call.name && !modifiedFiles.contains path then modifiedFiles := modifiedFiles.push path
  readFiles := readFiles.filter (!modifiedFiles.contains ·)
  let files (tag : String) (paths : Array String) :=
    if paths.isEmpty then "" else s!"\n\n<{tag}>\n{String.intercalate "\n" paths.toList}\n</{tag}>"
  let summary := summary ++ files "read-files" readFiles ++ files "modified-files" modifiedFiles
  let checkpoint ← Prompt.update #[] parts settings.tools
  let fields := [("type", toJson "compaction"), ("firstKeptEntryId", toJson (str kept "id")),
    ("summary", toJson summary), ("tokensBefore", toJson tokensBefore), ("usage", toJson usage),
    ("details", Json.mkObj [("readFiles", toJson readFiles), ("modifiedFiles", toJson modifiedFiles)])]
  let fields := checkpoint.elim fields (fun m => fields ++ [("systemMessage", toJson (Message.system m))])
  if ← cancelled then throw (IO.userError "Compaction aborted")
  let saved ← (commit.getD (Session.append session)) (Json.mkObj fields)
  return some (saved, { summary, tokensBefore, timestamp := ← nowMs, usage := some usage })

end LeanPi.Interactive
