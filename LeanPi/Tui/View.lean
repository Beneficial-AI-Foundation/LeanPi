import LeanPi.Types
import LeanPi.Tui.Editor
import Std.Data.HashMap

namespace LeanPi.Tui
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
    let mut style := ""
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
      tokens := tokens + reply.usage.totalTokens
      cost := cost + reply.usage.cost.total
      if reply.usage.totalTokens > 0 then context := reply.usage.totalTokens
  return (tokens, cost, context)

private def toolRows (theme : Palette) (columns : Nat) (expanded : Bool)
    (call : ToolCall) (result : Option ToolResultMessage) : Array String :=
  let status := result.elim "" (fun r => if r.isError then " · error" else " · done")
  let style := bg theme (result.elim "toolPendingBg" (fun r => if r.isError then "toolErrorBg" else "toolSuccessBg"))
  let label := (if expanded then "▾ " else "▸ ") ++ "Tool: " ++ Renderer.plain call.name ++ status
  let args := if call.arguments.isNull then "" else "\n  " ++ Renderer.plain call.arguments.compress
  let resultText := (result.map (fun r => Renderer.plain (blockText r.content))).getD ""
  let body := if expanded then args ++ (if resultText.isEmpty then "" else "\n  " ++ resultText)
    else if resultText.isEmpty then ""
      else "\n  " ++ Renderer.clip (columns - 2) ((resultText.splitOn "\n").headD "")
  panel columns style (fg theme "toolTitle" ++ label ++ fg theme "toolOutput" ++ body)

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
            | .toolCall call => toolRows theme columns expanded call (transcript.results[call.id]?)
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

def frame (input : FrameInput) : Renderer.Frame := Id.run do
  let { theme, columns, rows, editor, chat, scroll, overlays, status, footer } := input
  let editorRows := editor.rows (columns - 3)
  let (cursorRow, cursorCol) := editor.position editorRows
  let editorLimit := min editorRows.size (max 1 (rows / 4))
  let firstEditorRow := min (cursorRow - (editorLimit - 1)) (editorRows.size - editorLimit)
  let startPrompt := styled theme "accent" "› "
  let editorLines := (editorRows.extract firstEditorRow (firstEditorRow + editorLimit)).mapIdx
    (fun i line => (if i == 0 then startPrompt else "  ") ++ line.text)
  let header := styled theme "border" ("── " ++ (if status.isEmpty then "LeanPi" else status))
  let footer := footer.map (styled theme "muted")
  let chatRoom := rows - editorLines.size - overlays.size - footer.size - 1
  let chatEnd := chat.size - min scroll (chat.size - chatRoom)
  let visible := if chatRoom == 0 then #[] else chat.extract (chatEnd - chatRoom) chatEnd
  let blank := Array.replicate (chatRoom - visible.size) ""
  let body := blank ++ visible ++ overlays
  let lines := (body ++ #[header] ++ editorLines ++ footer).map (Renderer.clip columns)
  let cursor := (body.size + 1 + cursorRow - firstEditorRow, 2 + cursorCol)
  if rows <= 2 then
    return { columns, rows, lines := editorLines.map (Renderer.clip columns)
             cursor := (0, 2 + cursorCol) }
  return { columns, rows, lines := lines.extract 0 rows, cursor }

end LeanPi.Tui
