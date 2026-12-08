import CODE.LeanPi.Tui.Theme

namespace LeanPi.Tui
open Lean

def bindingTable : Array (String × Array String) := #[
  ("tui.editor.cursorUp", #["up"]), ("tui.editor.cursorDown", #["down"]),
  ("tui.editor.historyPrevious", #[]), ("tui.editor.historyNext", #[]),
  ("tui.editor.cursorLeft", #["left", "ctrl+b"]), ("tui.editor.cursorRight", #["right", "ctrl+f"]),
  ("tui.editor.cursorWordLeft", #["alt+left", "ctrl+left", "alt+b"]),
  ("tui.editor.cursorWordRight", #["alt+right", "ctrl+right", "alt+f"]),
  ("tui.editor.cursorLineStart", #["home", "ctrl+a"]),
  ("tui.editor.cursorLineEnd", #["end", "ctrl+e"]),
  ("tui.editor.jumpForward", #["ctrl+]"]), ("tui.editor.jumpBackward", #["ctrl+alt+]"]),
  ("tui.editor.deleteCharBackward", #["backspace"]), ("tui.editor.deleteCharForward", #["delete", "ctrl+d"]),
  ("tui.editor.deleteWordBackward", #["ctrl+w", "alt+backspace"]),
  ("tui.editor.deleteWordForward", #["alt+d", "alt+delete"]),
  ("tui.editor.deleteToLineStart", #["ctrl+u"]), ("tui.editor.deleteToLineEnd", #["ctrl+k"]),
  ("tui.editor.yank", #["ctrl+y"]), ("tui.editor.yankPop", #["alt+y"]),
  ("tui.editor.undo", #["ctrl+-"]),
  ("tui.input.newLine", #["shift+enter", "ctrl+j"]), ("tui.input.submit", #["enter"]),
  ("tui.input.tab", #["tab"]), ("tui.select.up", #["up"]), ("tui.select.down", #["down"]),
  ("tui.select.pageUp", #["pageup"]), ("tui.select.pageDown", #["pagedown"]),
  ("tui.select.confirm", #["enter"]), ("tui.select.cancel", #["escape", "ctrl+c"]),
  ("tui.altScreen.pageUp", #["pageup", "ctrl+pageup"]),
  ("tui.altScreen.pageDown", #["pagedown", "ctrl+pagedown"]),
  ("tui.altScreen.lineUp", #[]), ("tui.altScreen.lineDown", #[]),
  ("tui.altScreen.halfPageUp", #[]), ("tui.altScreen.halfPageDown", #[]),
  ("tui.altScreen.top", #["ctrl+home"]), ("tui.altScreen.bottom", #["ctrl+end"]),
  ("app.interrupt", #["escape"]), ("app.clear", #["ctrl+c"]), ("app.exit", #["ctrl+d"]),
  ("app.session.new", #[]), ("app.session.tree", #[]), ("app.session.resume", #[]), ("app.session.fork", #[]),
  ("app.model.select", #["ctrl+l"]), ("app.model.cycleForward", #["ctrl+p"]),
  ("app.model.cycleBackward", #["ctrl+shift+p"]), ("app.tools.expand", #["ctrl+o"]),
  ("app.thinking.toggle", #["ctrl+t"]), ("app.thinking.cycle", #["shift+tab"]),
  ("app.message.copy", #["ctrl+x"]), ("app.message.followUp", #["alt+enter"])
]

private def keyName (key : String) : String :=
  let parts := key.toLower.splitOn "+"
  let base := if key.endsWith "+" then "+" else parts.getLast?.getD ""
  let base := if base == "esc" then "escape" else if base == "return" then "enter" else base
  let mods := parts.dropLast
  String.join ((["ctrl", "alt", "shift", "super"].filter mods.contains).map (· ++ "+")) ++ base

abbrev Bindings := Array (String × Array String)

def loadBindings (json : Json) : Bindings :=
  bindingTable.map fun (action, keys) =>
    let value := (json.getObjVal? action).toOption.getD .null
    let configured := (value.getStr?.toOption.map fun s => #[s]).or
      (fromJson? (α := Array String) value).toOption
    (action, (configured.getD keys).map keyName)

structure Config where
  dir : System.FilePath
  bindings : Bindings
  theme : String
  palette : Palette
  themes : Array Theme
  hideThinking : Bool
  doubleEscape : Bool
  warnings : Array String := #[]

def loadConfig (paths : Resources.Paths) (initialTheme : Option String := none) : IO Config := do
  let dir := paths.dir
  let (themes, themeWarnings) ← loadThemes paths.themes
  let mut warnings := themeWarnings
  let keys ← try Resources.readJson (dir / "keybindings.json") catch _ =>
    warnings := warnings.push "Could not read keybindings.json"
    pure (Json.mkObj [])
  let mut theme := (initialTheme.or (paths.setting "theme")).getD "system"
  let palette ← try loadTheme themes theme catch error =>
    warnings := warnings.push error.toString
    theme := "system"
    loadTheme themes theme
  return {
    dir, theme, palette, themes, warnings, bindings := loadBindings keys
    hideThinking := (paths.setting "hideThinkingBlock").getD false
    doubleEscape := (paths.setting "doubleEscapeAction").getD "tree" == "tree"
  }

def Bindings.matches (bindings : Bindings) (name action : String) : Bool :=
  ((bindings.find? (·.1 == action)).map (·.2.contains name)).getD false

end LeanPi.Tui
