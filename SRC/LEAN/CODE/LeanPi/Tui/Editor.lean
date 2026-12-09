import CODE.LeanPi.Tui.Config

namespace LeanPi.Tui

structure Editor where
  text : Array Char := #[]
  cursor : Nat := 0
  history : Array String := #[]
  historyIndex : Option Nat := none
  draft : Array Char := #[]
  undo : List (Array Char × Nat) := []
  kills : List (Array Char) := []
  yank : Option (Nat × Nat) := none
  jump : Option Bool := none
  deriving Inhabited

namespace Editor

def value (editor : Editor) : String := String.ofList editor.text.toList

def clear (editor : Editor) : Editor := { history := editor.history, kills := editor.kills }

def submitted (editor : Editor) (value : String) : Editor :=
  { editor.clear with history :=
    if editor.history.back? == some value then editor.history else editor.history.push value }

def replace (editor : Editor) (start stop : Nat) (text : Array Char) : Editor :=
  if start == stop && text.isEmpty then editor else
    { editor with
      text := editor.text.extract 0 start ++ text ++ editor.text.extract stop editor.text.size
      cursor := start + text.size
      undo := (editor.text, editor.cursor) :: editor.undo.take 99
      historyIndex := none
      yank := none }

def insert (editor : Editor) (text : String) : Editor :=
  editor.replace editor.cursor editor.cursor
    ((Renderer.plain (text.replace "\r\n" "\n" |>.replace "\r" "\n")).toList.toArray)

def browse (editor : Editor) (older : Bool) : Editor := Id.run do
  if editor.history.isEmpty then return editor
  let last := editor.history.size
  let index := editor.historyIndex.getD last
  let next := if older then index - 1 else min last (index + 1)
  if next == index then return editor
  let draft := if index == last then editor.text else editor.draft
  let text := (editor.history[next]?.map (·.toList.toArray)).getD draft
  return { editor with
    text, cursor := text.size, draft, undo := [], yank := none
    historyIndex := if next == last then none else some next }

structure Row where
  text : String := ""
  start : Nat := 0
  stop : Nat := 0
  columns : Nat := 0
  deriving Inhabited

def rows (editor : Editor) (width : Nat) : Array Row := Id.run do
  let width := max 1 width
  let mut rows := #[]
  let mut line : Row := {}
  for cell in Renderer.cells editor.value do
    let next := line.stop + cell.chars
    if cell.text == "\n" then
      rows := rows.push line
      line := { start := next, stop := next }
    else
      let columns := min cell.columns width
      let text := if cell.columns > width then "�" else cell.text
      if line.columns + columns > width then
        rows := rows.push line
        line := { start := line.stop, stop := line.stop }
      line := { line with text := line.text ++ text, columns := line.columns + columns, stop := next }
  return rows.push line

def position (editor : Editor) (rows : Array Row) : Nat × Nat :=
  let row := (rows.findIdx? (·.start > editor.cursor)).getD rows.size - 1
  (row, Renderer.width (String.ofList (editor.text.extract rows[row]!.start editor.cursor).toList))

private def moved (editor : Editor) (cursor : Nat) : Editor := { editor with cursor, yank := none }

private def vertical (editor : Editor) (width : Nat) (up : Bool) : Editor := Id.run do
  let rows := editor.rows width
  let (row, column) := editor.position rows
  if (up && row == 0) || (!up && row + 1 >= rows.size) then return editor.browse up
  let target := rows[if up then row - 1 else row + 1]!
  let mut used := 0
  let mut cursor := target.start
  for cell in Renderer.cells target.text do
    if used + cell.columns > column then break
    used := used + cell.columns
    cursor := cursor + cell.chars
  if let some next := rows[if up then row else row + 2]? then
    if cursor == next.start && cursor == target.stop then
      cursor := cursor - ((Renderer.cells target.text).back?.map (·.chars)).getD 0
  return editor.moved cursor

private def findBack (editor : Editor) (test : Char → Bool) : Option Nat :=
  ((editor.text.extract 0 editor.cursor).reverse.findIdx? test).map (editor.cursor - 1 - ·)

private def lineStart (editor : Editor) : Nat :=
  (editor.findBack (· == '\n')).map (· + 1) |>.getD 0

private def lineEnd (editor : Editor) : Nat :=
  editor.cursor + ((editor.text.extract editor.cursor editor.text.size).findIdx? (· == '\n')).getD
    (editor.text.size - editor.cursor)

private def charBoundary (editor : Editor) (left : Bool) : Nat := Id.run do
  let mut offset := 0
  for cell in Renderer.cells editor.value do
    if left && offset + cell.chars >= editor.cursor then return offset
    offset := offset + cell.chars
    if !left && offset > editor.cursor then return offset
  return if left then 0 else editor.text.size

private def wordType (c : Char) : Nat :=
  if c.isWhitespace then 0 else if c.isAlphanum || c == '_' then 1 else 2

private def wordBoundary (editor : Editor) (left : Bool) : Nat := Id.run do
  let tail := if left then (editor.text.extract 0 editor.cursor).toList.reverse
    else (editor.text.extract editor.cursor editor.text.size).toList
  let space := tail.takeWhile (·.isWhitespace)
  let tail := tail.drop space.length
  let word := tail.takeWhile (fun c => wordType c == wordType (tail.headD ' '))
  return if left then editor.cursor - space.length - word.length else editor.cursor + space.length + word.length

private def kill (editor : Editor) (a b : Nat) : Editor :=
  if a == b then editor else
    { editor.replace a b #[] with kills := editor.text.extract a b :: editor.kills.take 49 }

private def pasteKill (editor : Editor) (index start stop : Nat) : Editor :=
  match editor.kills[index]? with
  | none => editor
  | some text => { editor.replace start stop text with yank := some (index, start) }

def key (editor : Editor) (width : Nat) (bindings : Bindings) (name text : String) : Editor := Id.run do
  let binding := bindings.matches name
  let action := fun suffix => binding ("tui.editor." ++ suffix)
  if let some backwards := editor.jump then
    let editor := { editor with jump := none }
    let some target := text.toList.head? | return editor
    let found := if backwards then
        editor.findBack (· == target)
      else ((editor.text.extract (editor.cursor + 1) editor.text.size).findIdx? (· == target)).map
        (· + editor.cursor + 1)
    return editor.moved (found.getD editor.cursor)
  if action "historyPrevious" then return editor.browse true
  if action "historyNext" then return editor.browse false
  if action "cursorUp" then return editor.vertical width true
  if action "cursorDown" then return editor.vertical width false
  if action "cursorLeft" then return editor.moved (editor.charBoundary true)
  if action "cursorRight" then return editor.moved (editor.charBoundary false)
  if action "cursorWordLeft" then return editor.moved (editor.wordBoundary true)
  if action "cursorWordRight" then return editor.moved (editor.wordBoundary false)
  if action "cursorLineStart" then return editor.moved editor.lineStart
  if action "cursorLineEnd" then return editor.moved editor.lineEnd
  if action "jumpForward" then return { editor with jump := some false }
  if action "jumpBackward" then return { editor with jump := some true }
  if action "deleteCharBackward" then return editor.replace (editor.charBoundary true) editor.cursor #[]
  if action "deleteCharForward" then return editor.replace editor.cursor (editor.charBoundary false) #[]
  if action "deleteWordBackward" then return editor.kill (editor.wordBoundary true) editor.cursor
  if action "deleteWordForward" then return editor.kill editor.cursor (editor.wordBoundary false)
  if action "deleteToLineStart" then return editor.kill editor.lineStart editor.cursor
  if action "deleteToLineEnd" then return editor.kill editor.cursor editor.lineEnd
  if action "yank" then return editor.pasteKill 0 editor.cursor editor.cursor
  if action "yankPop" then
    let some (index, start) := editor.yank | return editor
    return editor.pasteKill ((index + 1) % editor.kills.length) start editor.cursor
  if action "undo" then
    let (text, cursor) :: rest := editor.undo | return editor
    return { editor with text, cursor, undo := rest, yank := none, historyIndex := none }
  if binding "tui.input.newLine" then return editor.insert "\n"
  return editor.insert text

end Editor
end LeanPi.Tui
