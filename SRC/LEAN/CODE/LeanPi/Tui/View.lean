import CODE.LeanPi.Types
import CODE.LeanPi.Tui.Editor
import Std.Data.HashMap
import CODE.LeanPi.Compat.Json

namespace LeanPi.Tui
open Lean
open Renderer (esc)

private def reset := esc ++ "0m"

def styled (palette : Palette) (key text : String) : String :=
  fg palette key ++ text ++ reset

private def panel (columns : Nat) (color text : String) : Array String :=
  (Renderer.wrap columns text).map (fun row => color ++ row ++ reset)

private partial def inlineMarkup (palette : Palette) (source : List Char) (style : String) : String :=
  match source with
  | [] => ""
  | '\\' :: c :: rest => String.singleton c ++ inlineMarkup palette rest style
  | c :: rest =>
    let marker := if c == '*' && rest.head? == some '*' then "**" else String.singleton c
    let decoration := if c == '`' then fg palette "mdCode" else if marker == "**" then esc ++ "1m"
      else if c == '*' || c == '_' then esc ++ "3m" else ""
    if !decoration.isEmpty then
      let content := if marker == "**" then rest.drop 1 else rest
      let parts := (String.ofList content).splitOn marker
      if let item :: following :: tail := parts then
        if !item.isEmpty then
          decoration ++ item ++ reset ++ style ++
            inlineMarkup palette (String.intercalate marker (following :: tail)).toList style
        else String.singleton c ++ inlineMarkup palette rest style
      else String.singleton c ++ inlineMarkup palette rest style
    else String.singleton c ++ inlineMarkup palette rest style

def markdown (palette : Palette) (columns : Nat) (text : String) : Array String := Id.run do
  let mut fence : Option String := none
  let mut rows := #[]
  for line in (Renderer.plain text).splitOn "\n" do
    let trimmed := line.trimAsciiStart.toString
    let delimiter := if trimmed.startsWith "```" then some "```"
      else if trimmed.startsWith "~~~" then some "~~~" else none
    let mut style := fg palette "text"
    let mut content := line
    if let some opener := fence then
      if delimiter == some opener then
        fence := none
        style := fg palette "muted"
        content := "  └"
      else
        style := fg palette "mdCodeBlock"
        content := "  │ " ++ line
    else if let some opener := delimiter then
      fence := delimiter
      style := fg palette "muted"
      content := "  ┌ " ++ ((trimmed.drop opener.length).toString.trimAscii.toString)
    else
      if trimmed.startsWith "# " || trimmed.startsWith "## " || trimmed.startsWith "### " ||
          trimmed.startsWith "#### " || trimmed.startsWith "##### " || trimmed.startsWith "###### " then
        style := fg palette "mdHeading" ++ esc ++ "1m"
        content := ((trimmed.dropWhile (· == '#')).drop 1).toString
      else if trimmed.startsWith "> " then
        style := fg palette "mdQuote"
        content := "│ " ++ (trimmed.drop 2).toString
      else if trimmed.startsWith "- " || trimmed.startsWith "* " then
        content := "• " ++ (trimmed.drop 2).toString
      content := inlineMarkup palette content.toList style
    rows := rows ++ Renderer.wrap columns (style ++ content ++ reset)
  return rows

def blockText (blocks : Array ContentBlock) : String :=
  String.intercalate "\n" <| blocks.toList.filterMap fun block =>
    match block with
    | .text b => some b.text
    | .image _ => some "[image]"
    | _ => none

private def messageText : TextOrBlocks → String
  | .text text => text
  | .blocks blocks => blockText blocks

structure Transcript where
  messages : Array Message := #[]
  partialMessage : Option AssistantMessage := none
  results : Std.HashMap String ToolResultMessage := {}
  toolOutput : Std.HashMap String String := {}
  deriving Inhabited

def Transcript.append (transcript : Transcript) (message : Message) : Transcript :=
  let results := match message with
    | .toolResult result => transcript.results.insert result.toolCallId result
    | _ => transcript.results
  { transcript with messages := transcript.messages.push message, results }

def Transcript.ofMessages (messages : Array Message) : Transcript :=
  messages.foldl Transcript.append {}

def Transcript.lastReply (transcript : Transcript) : Option String :=
  transcript.messages.toList.reverse.findSome? fun message =>
    match message with
    | .assistant reply => let text := blockText reply.content
                          if text.isEmpty then none else some text
    | _ => none

def Transcript.used (transcript : Transcript) : Nat × Float × Nat := Id.run do
  let mut tokens := 0
  let mut cost := 0
  let mut context := 0
  for message in transcript.messages do
    if let .assistant reply := message then
      tokens := tokens + reply.usage.contextTokens
      cost := cost + reply.usage.cost.total
      if reply.usage.contextTokens > 0 then context := reply.usage.contextTokens
    if let .compactionSummary summary := message then
      if let some usage := summary.usage then
        tokens := tokens + usage.contextTokens
        cost := cost + usage.cost.total
  return (tokens, cost, context)

def Transcript.editorUsage (transcript : Transcript) : Usage × Option Nat := Id.run do
  let accumulate (usage : Usage) (reply : AssistantMessage) : Usage :=
    { input := usage.input + reply.usage.input, output := usage.output + reply.usage.output
      cacheRead := usage.cacheRead + reply.usage.cacheRead, cacheWrite := usage.cacheWrite + reply.usage.cacheWrite
      cost := { total := usage.cost.total + reply.usage.cost.total } }
  let mut usage : Usage := {}
  let mut latest := none
  for message in transcript.messages do
    if let .compactionSummary _ := message then latest := none
    else if let .assistant reply := message then
      unless reply.stopReason == .error || reply.stopReason == .aborted do
        usage := accumulate usage reply
        if reply.usage.contextTokens > 0 then latest := some reply.usage.contextTokens
  if let some reply := transcript.partialMessage then
    usage := accumulate usage reply
    if reply.usage.contextTokens > 0 then latest := some reply.usage.contextTokens
  return (usage, latest)

private def stringArg (args : Json) (key : String) : String :=
  (args.getObjValAs? String key).toOption.getD ""

private def toolArgs (call : ToolCall) : String :=
  if call.name == "bash" then (stringArg call.arguments "command").replace "\n" " "
  else if ["read", "edit", "write"].contains call.name then
    let path := stringArg call.arguments "path"
    let offset := (call.arguments.getObjValAs? Nat "offset").toOption
    let limit := (call.arguments.getObjValAs? Nat "limit").toOption
    if call.name == "read" && (offset.isSome || limit.isSome) then
      let start := offset.getD 1
      path ++ s!":{start}" ++ (limit.map (fun n => s!"-{start + n - 1}")).getD ""
    else path
  else if (call.arguments.getObj?.toOption.map (·.isEmpty)).getD true then "" else call.arguments.compress

private def editDiff (args : Json) : List (String × String) :=
  let edits := (args.getObjVal? "edits").toOption.getD .null
  let edits := (edits.getStr?.toOption.bind (Compat.Json.parse · |>.toOption)).getD edits
  let edits := edits.getArr?.toOption.getD (if edits.isNull then #[args] else #[edits, args])
  edits.toList.flatMap fun edit =>
    if (edit.getObjValAs? String "oldText").isOk && (edit.getObjValAs? String "newText").isOk then
      ((stringArg edit "oldText").splitOn "\n").map (fun line => ("error", "- " ++ line)) ++
      ((stringArg edit "newText").splitOn "\n").map (fun line => ("success", "+ " ++ line))
    else []

private def toolRows (theme : Palette) (columns : Nat) (expanded : Bool)
    (call : ToolCall) (result : Option ToolResultMessage) (streaming : Option String) : Array String :=
  let status := result.elim (if streaming.isSome then " · running" else "") (fun r => if r.isError then " · error" else " · done")
  let style := bg theme (result.elim "toolPendingBg" (fun r => if r.isError then "toolErrorBg" else "toolSuccessBg"))
  let args := Renderer.plain (toolArgs call)
  let title := (if expanded then "▾ " else "▸ ") ++ "Tool: " ++ Renderer.plain call.name ++ status
  let room := columns - Renderer.width title - 1
  let args := if room == 0 || args.isEmpty then "" else " " ++
    (if Renderer.width args > room then Renderer.clip (room - 1) args ++ "…" else args)
  let label := title ++ args
  let resultText := result.map (blockText ·.content) |>.or streaming |>.getD ""
  let resultText := Renderer.plain resultText
  let output := if resultText.isEmpty then [] else (resultText.dropEnd (if resultText.endsWith "\n" then 1 else 0)).toString.splitOn "\n"
  let limit := if call.name == "bash" || call.name == "read" then 5 else 1
  let hidden := output.length - limit
  let preview := if expanded || hidden == 0 then output
    else if call.name == "bash" then s!"… {hidden} earlier lines (Ctrl+O)" :: output.drop hidden
    else output.take limit ++ [s!"… {hidden} more lines (Ctrl+O)"]
  let lines := panel columns style (fg theme "toolTitle" ++ label)
  let lines := lines ++ (preview.toArray.flatMap fun line => panel columns style (fg theme "toolOutput" ++ "  " ++ line))
  let diff := if expanded && call.name == "edit" && result.any (! ·.isError) then editDiff call.arguments else []
  lines ++ diff.toArray.flatMap (fun (color, line) => panel columns style (fg theme color ++ "  " ++ Renderer.plain line))

def Transcript.lines (transcript : Transcript) (theme : Palette) (columns : Nat)
    (expanded hideThinking : Bool) : Array String := Id.run do
  let messages := transcript.partialMessage.elim transcript.messages (fun m => transcript.messages.push (.assistant m))
  let mut rows := #[]
  for message in messages do
    let lines := match message with
      | .user user => panel columns (bg theme "userMessageBg")
        (fg theme "userMessageText" ++ "› " ++ Renderer.plain (messageText user.content))
      | .assistant reply => Id.run do
        let mut lines := #[]
        for block in reply.content do
          lines := lines ++ match block with
            | .text b => if b.text.isEmpty then #[] else markdown theme columns b.text
            | .image _ => #["[image]"]
            | .thinking b =>
              if hideThinking || b.thinking.isEmpty then #[]
              else panel columns (fg theme "thinkingText") ("Thinking · " ++ Renderer.plain b.thinking)
            | .toolCall call => toolRows theme columns expanded call (transcript.results[call.id]?) (transcript.toolOutput[call.id]?)
        if let some error := reply.errorMessage then
          lines := lines ++ Renderer.wrap columns (styled theme
            (if reply.stopReason == .aborted then "warning" else "error") (Renderer.plain error))
        return lines
      | .bashExecution m => Renderer.wrap columns (Renderer.plain ("$ " ++ m.command ++ "\n" ++ m.output))
      | .custom m => if m.display then markdown theme columns (messageText m.content) else #[]
      | .branchSummary m => markdown theme columns m.summary
      | .compactionSummary m => markdown theme columns m.summary
      | _ => #[]
    unless lines.isEmpty do rows := rows ++ lines ++ #[""]
  return rows

structure Choice where
  id : String
  label : String
  deriving BEq, Inhabited

structure Menu where
  title : String
  choices : Array Choice
  query : String := ""
  selected : Nat := 0
  deriving Inhabited

namespace Menu

def filtered (menu : Menu) : Array Choice :=
  let parts := (menu.query.toLower.splitOn " ").filter (! ·.isEmpty)
  menu.choices.filter fun item =>
    let haystack := (item.label ++ " " ++ item.id).toLower
    parts.all (fun needle => (haystack.splitOn needle).length > 1)

def current (menu : Menu) : Option Choice := menu.filtered[menu.selected]?

def move (menu : Menu) (down : Bool) (step : Nat) : Menu :=
  let size := menu.filtered.size
  let selected := if size == 0 then 0
    else if step == 1 then (menu.selected + (if down then 1 else size - 1)) % size
    else min (size - 1) (if down then menu.selected + step else menu.selected - step)
  { menu with selected }

def lines (menu : Menu) (theme : Palette) (limit : Nat) (showQuery : Bool := true) : Array String := Id.run do
  let selection := menu.filtered
  let take := limit - 1
  let start := min (menu.selected - take / 2) (selection.size - take)
  let title := menu.title ++ (if showQuery then " › " ++ menu.query else "")
  let mut rows := #[styled theme "accent" (Renderer.plain title)]
  if selection.isEmpty then rows := rows.push (styled theme "dim" "  No matches")
  for i in [start:min selection.size (start + take)] do
    let label := Renderer.plain selection[i]!.label
    let selected := i == menu.selected
    rows := rows.push ((if selected then bg theme "selectedBg" ++ fg theme "accent" ++ "› " else "  ") ++ label ++ reset)
  return rows.extract 0 limit

end Menu

structure FrameInput where
  theme : Palette
  columns : Nat
  rows : Nat
  editor : Editor
  chat : Array String
  scroll : Nat
  overlays : Array String
  status : String
  footer : Array String
  editorRows : Option Extension.EditorRows := none

def frame (input : FrameInput) : Renderer.Frame := Id.run do
  let { theme, columns, rows, editor, chat, scroll, overlays, status, footer, editorRows } := input
  let inputRows := editor.rows (columns - 3)
  let (cursorRow, cursorCol) := editor.position inputRows
  let editorLimit := min inputRows.size (max 1 (rows / 4))
  let firstEditorRow := min (cursorRow - (editorLimit - 1)) (inputRows.size - editorLimit)
  let startPrompt := styled theme "accent" "› "
  let editorLines := (inputRows.extract firstEditorRow (firstEditorRow + editorLimit)).mapIdx
    (fun i line => (if i == 0 then startPrompt else "  ") ++ line.text)
  let header := styled theme "border" ("── " ++ (if status.isEmpty then "LeanPi" else status))
  let room := rows - editorLines.size - overlays.size - 1
  let above := editorRows.map (fun r => r.above.extract 0 room) |>.getD #[]
  let below := editorRows.map (fun r => r.below.extract 0 (room - above.size)) |>.getD (footer.map (styled theme "muted"))
  let chatRoom := room - above.size - below.size
  let chatEnd := chat.size - min scroll (chat.size - chatRoom)
  let visible := if chatRoom == 0 then #[] else chat.extract (chatEnd - chatRoom) chatEnd
  let blank := Array.replicate (chatRoom - visible.size) ""
  let body := blank ++ visible ++ overlays ++ above
  let lines := (body ++ #[header] ++ editorLines ++ below).map (Renderer.clip columns)
  let cursor := (body.size + 1 + cursorRow - firstEditorRow, 2 + cursorCol)
  if rows <= 2 then
    return { columns, rows, lines := editorLines.map (Renderer.clip columns)
             cursor := (0, 2 + cursorCol) }
  return { columns, rows, lines := lines.extract 0 rows, cursor }

end LeanPi.Tui
