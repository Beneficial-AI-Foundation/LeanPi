import CODE.LeanPi.Tui.Editor

open LeanPi.Tui

private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError ("TUI test failed: " ++ label))

def main : IO Unit := do
  let esc := Renderer.esc
  let plain := "猫e\u0301👩‍💻🇮🇹✈️"
  check "CJK, combining marks, emoji joiners, flags and presentation selectors" (Renderer.width plain == 9)
  check "ANSI, OSC and nonprinting controls are zero-width"
    (Renderer.width (esc ++ "31m猫" ++ esc ++ "0m" ++ "\x1b]8;;https://example.test\x1b\\a\x1b]8;;\x1b\\") == 3)
  check "terminal control output is sanitized before styling"
    (Renderer.plain "a\x1b]52;c;unsafe\x07\r\n猫\x9b" == "a]52;c;unsafe\n猫")
  check "wrapping keeps combining marks with a double-width base"
    (Renderer.wrap 3 "a猫\u0301b\n猫猫" == #["a猫\u0301", "b", "猫", "猫"])
  check "SGR styling continues across wrapped lines"
    (Renderer.wrap 2 (esc ++ "31m猫a" ++ esc ++ "0m") ==
      #[esc ++ "31m猫" ++ esc ++ "0m", esc ++ "31ma" ++ esc ++ "0m"])
  check "never draw a wide glyph in a one-column viewport" (Renderer.wrap 1 "猫" == #["�"])
  let frame : Renderer.Frame := { columns := 12, rows := 5, lines := #["same", "old", "obsolete"], cursor := (4, 2) }
  let next := { frame with lines := #["same", "new"] }
  let output := Renderer.diff (some frame) next
  check "unchanged frames do no I/O" ((Renderer.diff (some frame) frame).isEmpty)
  check "changed and vacated rows repaint in one synchronized update"
    (output.startsWith Renderer.syncStart && output.endsWith Renderer.syncEnd &&
      (output.splitOn (esc ++ "2;1H" ++ esc ++ "2Knew")).length == 2 &&
      (output.splitOn (esc ++ "3;1H" ++ esc ++ "2K")).length == 2 &&
      (output.splitOn (esc ++ "1;1H")).length == 1)
  check "resize clears and redraws unchanged content" ((Renderer.diff (some frame) { frame with columns := 10 })
    |>.startsWith (Renderer.syncStart ++ esc ++ "?25l" ++ esc ++ "2J"))
  let keys := loadBindings .null
  let editor : Editor := default
  let editor := editor.insert "é猫\nfoo bar" |>.key 20 keys "alt+b" "" |>.key 20 keys "ctrl+u" ""
  check "word movement and kill to line start work on the current line" (editor.value == "é猫\nbar")
  let editor := editor.key 20 keys "ctrl+y" "" |>.key 20 keys "ctrl+-" ""
  check "undo a yank" (editor.value == "é猫\nbar")
  let editor := editor.submitted editor.value |>.insert "draft"
  check "history restores multiline input and the current draft"
    ((editor.browse true).value == "é猫\nbar" && ((editor.browse true).browse false).value == "draft")
  IO.println "TUI renderer, terminal width, wrapping, and editor checks passed"
