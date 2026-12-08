namespace LeanPi.Tui

abbrev Palette := Array (String × (String × String))

namespace Renderer

def esc : String := "\x1b["

/-- Text from prompts, tools, files, and providers must never control the terminal. -/
def plain (text : String) : String :=
  String.join <| (text.replace "\r\n" "\n").toList.map fun c =>
    if c == '\t' then "    "
    else if c == '\n' || (c >= ' ' && (c < '\x7f' || c.toNat >= 160)) then String.singleton c
    else ""

@[extern "leanpi_tui_width"] private opaque nativeWidth (point : UInt32) : UInt32

private def regional (c : Char) : Bool := 0x1f1e6 <= c.toNat && c.toNat <= 0x1f1ff

def charWidth (c : Char) : Nat :=
  let n := c.toNat
  if n < 32 || (127 <= n && n < 160) || n == 0x200d || n == 0xfe0e ||
      n == 0xfe0f || (0x1f3fb <= n && n <= 0x1f3ff) || (0xe0020 <= n && n <= 0xe007f) then 0
  else if 0x1f300 <= n && n <= 0x1faff then 2
  else if regional c then 2
  else if n < 127 then 1
  else (nativeWidth n.toUInt32).toNat

structure Cell where
  text : String
  columns : Nat
  chars : Nat
  last : Char
  deriving Inhabited

private def pushChar (cells : Array Cell) (c : Char) : Array Cell := Id.run do
  let width := charWidth c
  if let some cell := cells.back? then
    if c != '\n' && cell.last != '\n' && cell.chars > 0 &&
        (width == 0 || cell.last.toNat == 0x200d ||
        (regional c && regional cell.last && cell.chars == 1)) then
      return cells.set! (cells.size - 1)
        { text := cell.text.push c, columns := max cell.columns (if c.toNat == 0xfe0f then 2 else width)
          chars := cell.chars + 1, last := c }
  return cells.push { text := String.singleton c, columns := width, chars := 1, last := c }

/-- Group combining marks, emoji modifiers, emoji joiners and flag pairs into display cells. -/
def cells (text : String) : Array Cell :=
  text.toList.foldl pushChar #[]

private def isFinal (c : Char) : Bool := c >= '@' && c <= '~'

private def controlString (chars : List Char) : List Char × List Char :=
  match chars with
  | [] => ([], [])
  | '\x07' :: rest => (['\x07'], rest)
  | '\x1b' :: '\\' :: rest => (['\x1b', '\\'], rest)
  | c :: rest =>
    let (sequence, after) := controlString rest
    (c :: sequence, after)

private partial def ansiCells (chars : List Char) (out : Array Cell) : Array Cell :=
  match chars with
  | [] => out
  | '\x1b' :: '[' :: rest =>
    let args := rest.takeWhile (! isFinal ·)
    match rest.drop args.length with
    | [] => out
    | last :: after =>
      let sequence := String.ofList ('\x1b' :: '[' :: args ++ [last])
      let out := if last == 'm' then out.push ⟨sequence, 0, 0, last⟩ else out
      ansiCells after out
  | '\x1b' :: kind :: rest =>
    if [']', 'P', '_', '^', 'X', 'G'].contains kind then
      let (sequence, after) := controlString rest
      let sequence := String.ofList ('\x1b' :: kind :: sequence)
      let out := if sequence.startsWith "\x1b]8;" then out.push ⟨sequence, 0, 0, kind⟩ else out
      ansiCells after out
    else ansiCells rest out
  | '\x1b' :: [] => out
  | c :: rest => ansiCells rest (pushChar out c)

def width (text : String) : Nat :=
  (ansiCells text.toList #[]).foldl (fun total cell => total + cell.columns) 0

/-- Retain colors and text while discarding control commands in an extension status. -/
def styledLine (text : String) : String :=
  let text := text.replace "\r\n" " " |>.replace "\r" " " |>.replace "\n" " "
  (ansiCells text.toList #[]).foldl (init := "") fun out cell =>
    if cell.chars > 0 then out ++ plain cell.text
    else if cell.last == 'm' &&
        ((cell.text.drop 2).dropEnd 1).toString.toList.all (fun c => c.isDigit || c == ';' || c == ':') then
      out ++ cell.text
    else out

private def linkEnd : String := "\x1b]8;;\x1b\\"

def wrap (columns : Nat) (text : String) : Array String := Id.run do
  let columns := max 1 columns
  let mut sgr := ""
  let mut link := ""
  let mut line := ""
  let mut used := 0
  let mut lines := #[]
  for cell in ansiCells text.toList #[] do
    if cell.chars == 0 then
      if cell.last == 'm' then
        sgr := if cell.text == esc ++ "0m" || cell.text == esc ++ "m" then "" else sgr ++ cell.text
      else
        link := if cell.text == linkEnd || cell.text == "\x1b]8;;\x07" then "" else cell.text
      line := line ++ cell.text
    else
      let newline := cell.text == "\n"
      let cell := if cell.columns > columns then { cell with text := "�", columns := 1 } else cell
      if newline || used + cell.columns > columns then
        lines := lines.push (line ++ (if link.isEmpty then "" else linkEnd) ++
          (if sgr.isEmpty then "" else esc ++ "0m"))
        line := sgr ++ link
        used := 0
      unless newline do
        line := line ++ cell.text
        used := used + cell.columns
  return lines.push (line ++ (if link.isEmpty then "" else linkEnd) ++
    (if sgr.isEmpty then "" else esc ++ "0m"))

def clip (columns : Nat) (text : String) : String :=
  if columns == 0 then "" else (wrap columns text)[0]!

structure Frame where
  columns : Nat
  rows : Nat
  lines : Array String
  cursor : Nat × Nat
  deriving BEq

def syncStart : String := esc ++ "?2026h"
def syncEnd : String := esc ++ "?2026l"

private def atCell (row column : Nat) : String := s!"{esc}{row + 1};{column + 1}H"

/-- A geometry change clears the screen. Otherwise repaint only changed or removed lines. -/
def diff (previous : Option Frame) (next : Frame) : String := Id.run do
  if previous == some next then return ""
  let reset := !previous.all (fun old => old.columns == next.columns && old.rows == next.rows)
  let full := previous.isNone || reset
  let oldLines := if full then #[] else (previous.map (·.lines)).getD #[]
  let mut output := if full then esc ++ "2J" else ""
  for row in [:min next.rows (max oldLines.size next.lines.size)] do
    let line := next.lines[row]?.getD ""
    if line != oldLines[row]?.getD "" then
      output := output ++ atCell row 0 ++ esc ++ "2K" ++ line ++ esc ++ "0m"
  return syncStart ++ esc ++ "?25l" ++ output ++
    atCell (min next.cursor.1 (next.rows - 1)) (min next.cursor.2 (next.columns - 1)) ++
    esc ++ "?25h" ++ syncEnd

end Renderer
end LeanPi.Tui
