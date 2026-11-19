import Lean.Data.Json
import LeanPi.Tui.Renderer

namespace LeanPi.Tui
open Lean
open Renderer (esc)

private def agentDir : IO System.FilePath := do
  let configured := (← IO.getEnv "PI_CODING_AGENT_DIR").getD ""
  if !configured.isEmpty && configured != "~" && !configured.startsWith "~/" then
    return ⟨configured⟩
  let home : System.FilePath := ⟨(← IO.getEnv "HOME").getD "."⟩
  if configured == "" then return home / ".pi" / "agent"
  if configured == "~" then return home
  return home / (configured.drop 2).toString

private def loadJson (path : System.FilePath) : IO Json := do
  let content ← IO.FS.readFile path
  let content := if content.startsWith "\uFEFF" then (content.drop 1).toString else content
  IO.ofExcept (Json.parse content)

private def optionalJson (path : System.FilePath) : IO Json :=
  try loadJson path catch
    | .noFileOrDirectory .. => pure .null
    | e => throw e

abbrev Palette := Array (String × (String × String))

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' <= c.toLower && c.toLower <= 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

private def rgbHex (color : String) : Option (Nat × Nat × Nat) := do
  let digits ← ((color.drop 1).toString.toList.mapM hexDigit : Option (List Nat))
  match digits with
  | [r, g, b] => some (17*r, 17*g, 17*b)
  | [r, rr, g, gg, b, bb] => some (16*r+rr, 16*g+gg, 16*b+bb)
  | _ => none

private def decimal (text : String) : Option Float := do
  let .num n ← (Json.parse text).toOption | none
  return n.toFloat

private def percent (text : String) : Option Float :=
  if text.endsWith "%" then (· / 100) <$> decimal (text.dropEnd 1).toString else none

private def rgbLinear (light chroma hue : Float) : Float × Float × Float :=
  let angle := hue * 0.0174532925199433
  let a := chroma * angle.cos
  let b := chroma * angle.sin
  let l := light + 0.3963377774*a + 0.2158037573*b
  let m := light - 0.1055613458*a - 0.0638541728*b
  let s := light - 0.0894841775*a - 1.2914855480*b
  let (l, m, s) := (l*l*l, m*m*m, s*s*s)
  (4.0767416621*l - 3.3077115913*m + 0.2309699292*s,
   -1.2684380046*l + 2.6097574011*m - 0.3413193965*s,
   -0.0041960863*l - 0.7034186147*m + 1.7076147010*s)

private def maxChroma (light hue : Float) : Float := Id.run do
  let mut low : Float := 0
  let mut high : Float := 0.5
  for _ in [:18] do
    let mid := (low + high) / 2
    let (r, g, b) := rgbLinear light mid hue
    if min r (min g b) >= 0 && max r (max g b) <= 1 then low := mid else high := mid
  return low

private def srgbByte (point : Float) : Nat :=
  let p := max 0 (min 1 point)
  let gamma := if p <= 0.0031308 then 12.92 * p else 1.055 * p.pow (1 / 2.4) - 0.055
  (gamma * 255 + 0.5).toUInt64.toNat

private def rgbPerceptual (color : String) : Option (Nat × Nat × Nat) := do
  let hsl := color.startsWith "okhsl("
  if !color.endsWith ")" then none else do
    let [first, second, third] := (((color.drop 6).dropEnd 1).toString.splitOn " ").filter
      (! ·.isEmpty) | none
    let (light, chroma, hue) ← if hsl then
      let hue ← decimal first
      let saturation ← percent second
      let light ← percent third
      if light < 0 || light > 1 || saturation < 0 || saturation > 1 then none else do
        let light := (light * light + 0.206 * light) / (1.1708737864 * (light + 0.03))
        -- shortcut: custom OKHSL interpolates in chroma up to the sRGB boundary until exact OKHSL interpolation is needed.
        some (light, saturation * maxChroma light hue, hue)
    else do
      let light ← (percent first).or (decimal first)
      let chroma ← decimal second
      let hue ← decimal third
      if light < 0 || light > 1 || chroma < 0 then none
      else some (light, min chroma (maxChroma light hue), hue)
    let (r, g, b) := rgbLinear light chroma hue
    return (srgbByte r, srgbByte g, srgbByte b)

private def rgbAnsi (rgb : Nat × Nat × Nat) : String × String :=
  let (r, g, b) := rgb
  let args := s!";2;{r};{g};{b}m"
  (esc ++ "38" ++ args, esc ++ "48" ++ args)

private def resolveColor (vars : Json) (start : Json) : Except String (String × String) := do
  let mut value := start
  let mut visited := #[]
  repeat
    if let .ok n := value.getNat? then
      if n <= 255 then return (s!"{esc}38;5;{n}m", s!"{esc}48;5;{n}m")
      throw "Invalid indexed color"
    let name ← value.getStr?
    if name == "" then return (esc ++ "39m", esc ++ "49m")
    if name.startsWith "#" || name.toLower.startsWith "okhsl(" || name.toLower.startsWith "oklch(" then
      let rgb := if name.startsWith "#" then rgbHex name else rgbPerceptual name.toLower
      let some rgb := rgb | throw "Invalid theme color"
      return rgbAnsi rgb
    if visited.contains name then throw "Circular theme variables"
    visited := visited.push name
    value ← vars.getObjVal? name
  throw "Invalid theme color"

-- The sRGB values of the UI tokens in Pi's bundled dark and light themes.
private def bundledColors (light : Bool) : Palette :=
  #[
    ("accent", "#a798d7", "#7459b4"), ("border", "#5fa8cc", "#3d8eb3"),
    ("muted", "#9da5a9", "#677176"), ("dim", "#7e888e", "#879095"),
    ("error", "#ea7f81", "#c8253d"), ("warning", "#cd9a22", "#8f6802"),
    ("success", "#68b78d", "#337e58"), ("userMessageText", "#dee0e1", "#3b3f41"),
    ("userMessageBg", "#213b49", "#dfe7ec"), ("toolTitle", "#dee0e1", "#3b3f41"),
    ("toolOutput", "#9da5a9", "#677176"), ("toolPendingBg", "#34383a", "#e4e5e6"),
    ("toolSuccessBg", "#254131", "#dee9e1"), ("toolErrorBg", "#5b282a", "#eee2e1"),
    ("thinkingText", "#96a0a4", "#7c868c"), ("mdHeading", "#cd9a22", "#8f6802"),
    ("mdCode", "#a798d7", "#7459b4"), ("mdCodeBlock", "#68b78d", "#337e58"),
    ("mdQuote", "#9da5a9", "#677176"), ("selectedBg", "#213b49", "#dfe7ec")
  ].map fun (key, dark, day) => (key, rgbAnsi ((rgbHex (if light then day else dark)).getD (0, 0, 0)))

def fg (palette : Palette) (key : String) : String :=
  ((palette.find? (·.1 == key)).map (·.2.1)).getD ""

def bg (palette : Palette) (key : String) : String :=
  ((palette.find? (·.1 == key)).map (·.2.2)).getD ""

private def safeName (name : String) : Bool :=
  !name.isEmpty && name != "." && name != ".." &&
    name.toList.all (fun c => c != '/' && c != '\\' && c >= ' ' && c != '\x7f')

def themeNames (dir : System.FilePath) : IO (Array String) := do
  let entries ← try (dir / "themes").readDir catch _ => pure #[]
  let custom := entries.filterMap fun entry =>
    let name := entry.fileName
    if name.endsWith ".json" then
      let name := (name.dropEnd 5).toString
      if safeName name && !#["dark", "light", "system"].contains name then some name else none
    else none
  return #["system", "dark", "light"] ++ custom.qsort (· < ·)

private def terminalLight : IO Bool := do
  let background := (((← IO.getEnv "COLORFGBG").getD "").splitOn ";").getLast?
  return (background >>= String.toNat?).any (fun n => n == 7 || (9 <= n && n <= 15))

def loadTheme (dir : System.FilePath) (name : String) : IO Palette := do
  let light ← terminalLight
  let name := match name.splitOn "/" with
    | [day, night] => if light then day else night
    | _ => name
  if name == "dark" || name == "light" || name == "system" then
    return bundledColors (name == "light" || name == "system" && light)
  unless safeName name do throw (IO.userError "Invalid theme name")
  let json ← loadJson (dir / "themes" / (name ++ ".json"))
  unless (json.getObjValAs? String "name").toOption == some name do
    throw (IO.userError "Theme name does not match its filename")
  let vars := (json.getObjVal? "vars").toOption.getD .null
  let colors ← IO.ofExcept (json.getObjVal? "colors" >>= Json.getObj?)
  let custom ← IO.ofExcept <| colors.toList.toArray.mapM fun (key, value) => do
    return (key, ← resolveColor vars value)
  let light := (json.getObjValAs? String "appearance").toOption.getD (if light then "light" else "dark") == "light"
  return custom ++ bundledColors light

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
  hideThinking : Bool
  doubleEscape : Bool
  warning : String := ""

def loadConfig : IO Config := do
  let dir ← agentDir
  let mut warning := ""
  let settings ← try optionalJson (dir / "settings.json") catch _ =>
    warning := "Could not read settings.json"
    pure .null
  let keys ← try optionalJson (dir / "keybindings.json") catch _ =>
    warning := "Could not read keybindings.json"
    pure .null
  let mut theme := (settings.getObjValAs? String "theme").toOption.getD "system"
  let palette ← try loadTheme dir theme catch _ =>
    warning := "Could not load the selected theme"
    theme := "system"
    loadTheme dir theme
  return {
    dir, theme, palette, warning, bindings := loadBindings keys
    hideThinking := (settings.getObjValAs? Bool "hideThinkingBlock").toOption.getD false
    doubleEscape := (settings.getObjValAs? String "doubleEscapeAction").toOption.getD "tree" == "tree"
  }

def Bindings.matches (bindings : Bindings) (name action : String) : Bool :=
  ((bindings.find? (·.1 == action)).map (·.2.contains name)).getD false

end LeanPi.Tui
