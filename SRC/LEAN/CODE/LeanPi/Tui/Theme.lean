import CODE.LeanPi.Resources
import CODE.LeanPi.Tui.Renderer
import CODE.LeanPi.Compat.Json

namespace LeanPi.Tui
open Lean System
open Renderer (esc)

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
  let .num n ← (Compat.Json.parse text).toOption | none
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

def hexFg (color : String) : Option String :=
  if color.startsWith "#" then (rgbHex color).map (fun rgb => (rgbAnsi rgb).1) else none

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
    if visited.contains name then throw s!"Circular theme variable reference: {name}"
    visited := visited.push name
    value ← (vars.getObjVal? name).mapError (fun _ => s!"Unknown theme variable: {name}")
  throw "Invalid theme color"

-- The sRGB values of the UI tokens in Pi's bundled dark and light themes.
private def bundledColors (light : Bool) : Palette :=
  #[
    ("accent", "#a798d7", "#7459b4"), ("border", "#5fa8cc", "#3d8eb3"),
    ("text", "#dee0e1", "#3b3f41"), ("borderAccent", "#a08ed5", "#8a72cb"),
    ("borderMuted", "#768186", "#9aa2a7"), ("scrollbarTrack", "#484e52", "#e1e3e4"),
    ("scrollbarThumb", "#97a0a5", "#96a0a4"), ("searchMatchText", "#9da5a9", "#677176"),
    ("customMessageText", "#9da5a9", "#677176"), ("customMessageLabel", "#a798d7", "#7459b4"),
    ("mdLink", "#69add0", "#2f7899"), ("mdLinkUrl", "#9da5a9", "#677176"),
    ("mdCodeBlockBorder", "#9da5a9", "#677176"), ("mdQuoteBorder", "#9da5a9", "#677176"),
    ("mdHr", "#9da5a9", "#677176"), ("mdListBullet", "#a798d7", "#7459b4"),
    ("toolDiffAdded", "#68b78d", "#337e58"), ("toolDiffRemoved", "#ea7f81", "#c8253d"),
    ("toolDiffContext", "#9da5a9", "#677176"), ("syntaxComment", "#9da5a9", "#677176"),
    ("syntaxKeyword", "#69add0", "#2f7899"), ("syntaxFunction", "#cd9a22", "#8f6802"),
    ("syntaxVariable", "#5db3ba", "#287a81"), ("syntaxString", "#de8d5a", "#a45417"),
    ("syntaxNumber", "#68b78d", "#337e58"), ("syntaxType", "#a798d7", "#7459b4"),
    ("syntaxOperator", "#9da5a9", "#677176"), ("syntaxPunctuation", "#9da5a9", "#677176"),
    ("thinkingOff", "#6c767b", "#c2c8ca"), ("thinkingMinimal", "#68808d", "#b5c4cb"),
    ("thinkingLow", "#5489a4", "#9fc2d5"), ("thinkingMedium", "#6185cc", "#a2b7e0"),
    ("thinkingHigh", "#9776e5", "#b5a5e8"), ("thinkingXhigh", "#de54c1", "#e585cd"),
    ("thinkingMax", "#fe5462", "#fe7479"), ("bashMode", "#5eb286", "#40976c"),
    ("searchMatchBg", "#4e2f1b", "#ede3dd"), ("customMessageBg", "#3a3055", "#e6e4ee"),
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

def requiredThemeColors : Array String := #[
  "accent", "border", "borderAccent", "borderMuted", "success", "error", "warning",
  "muted", "dim", "text", "thinkingText", "selectedBg", "userMessageBg", "userMessageText",
  "customMessageBg", "customMessageText", "customMessageLabel",
  "toolPendingBg", "toolSuccessBg", "toolErrorBg", "toolTitle", "toolOutput",
  "mdHeading", "mdLink", "mdLinkUrl", "mdCode", "mdCodeBlock", "mdCodeBlockBorder",
  "mdQuote", "mdQuoteBorder", "mdHr", "mdListBullet", "toolDiffAdded", "toolDiffRemoved", "toolDiffContext",
  "syntaxComment", "syntaxKeyword", "syntaxFunction", "syntaxVariable", "syntaxString", "syntaxNumber",
  "syntaxType", "syntaxOperator", "syntaxPunctuation", "thinkingOff", "thinkingMinimal", "thinkingLow",
  "thinkingMedium", "thinkingHigh", "thinkingXhigh", "bashMode"]

private def optionalThemeColors : Array (String × String) := #[
  ("scrollbarTrack", "muted"), ("scrollbarThumb", "text"), ("searchMatchBg", "selectedBg"),
  ("searchMatchText", "text"), ("thinkingMax", "thinkingXhigh")]

private def object (json : Json) (label : String) (keys : Option (Array String)) :
    Except String (Array (String × Json)) := do
  let entries ← (json.getObj?).mapError (fun _ => s!"{label}: expected an object")
  let entries := entries.toList.toArray
  if let some keys := keys then
    if let some (key, _) := entries.find? (fun (key, _) => !keys.contains key) then
      throw s!"{label}/{key}: unexpected property"
  return entries

structure Theme where
  name : String
  path : FilePath
  palette : Palette
  deriving Inhabited

private def parseTheme (path : FilePath) (json : Json) : Except String Theme := do
  let _ ← object json "" (some #["$schema", "name", "appearance", "vars", "colors", "export"])
  let name ← (json.getObjValAs? String "name").mapError (fun _ => "/name: expected a string")
  if name.contains '/' then
    throw s!"Invalid theme name \"{name}\": theme names cannot contain \"/\" because it is reserved for automatic light/dark theme settings."
  if name.isEmpty then throw "/name: expected a non-empty string"
  if let .ok schema := json.getObjVal? "$schema" then
    unless schema.getStr?.isOk do throw "/$schema: expected a string"
  if let .ok appearance := json.getObjVal? "appearance" then
    unless appearance.getStr?.toOption.any (fun a => ["dark", "light"].contains a) do
      throw "/appearance: expected dark or light"
  let colors ← (json.getObjVal? "colors").mapError (fun _ => "/colors: expected an object")
  let colors ← object colors "/colors" (some (requiredThemeColors ++ optionalThemeColors.map Prod.fst))
  let missing := (requiredThemeColors.filter fun key => !(colors.any (·.1 == key))).qsort (· < ·)
  unless missing.isEmpty do
    let tokens := String.intercalate "\n" (missing.toList.map ("  - " ++ ·))
    throw s!"Missing required color tokens:\n{tokens}\n\nPlease add these colors to your theme's \"colors\" object."
  let vars := (json.getObjVal? "vars").toOption.getD (Json.mkObj [])
  for (key, value) in ← object vars "/vars" none do
    let _ ← (resolveColor vars value).mapError (fun e => s!"/vars/{key}: {e}")
  if let .ok exported := json.getObjVal? "export" then
    for (key, value) in ← object exported "/export" (some #["pageBg", "cardBg", "infoBg"]) do
      let _ ← (resolveColor vars value).mapError (fun e => s!"/export/{key}: {e}")
  let mut palette ← colors.mapM fun (key, value) => do
    return (key, ← (resolveColor vars value).mapError (fun e => s!"/colors/{key}: {e}"))
  for (key, fallback) in optionalThemeColors do
    unless palette.any (·.1 == key) do
      if let some (_, color) := palette.find? (·.1 == fallback) then
        palette := palette.push (key, color)
  return { name, path, palette }

private def readTheme (path : FilePath) : IO Theme := do
  let some contents ← Settings.readOptional path | throw (IO.userError s!"Theme file disappeared: {path}")
  match Compat.Json.parse contents >>= parseTheme path with
  | .ok theme => return theme
  | .error message => throw (IO.userError s!"Invalid theme \"{path}\":\n{message}")

def loadThemes (paths : Array FilePath) : IO (Array Theme × Array String) := do
  let mut themes := #[]
  let mut warnings := #[]
  for path in paths do
    try
      let theme ← readTheme path
      unless theme.name == "system" do
        if let some winner := themes.find? (fun t : Theme => t.name == theme.name) then
          warnings := warnings.push s!"{path}: theme name \"{theme.name}\" collides with {winner.path}"
        else themes := themes.push theme
    catch error =>
      warnings := warnings.push error.toString
  return (themes, warnings)

def themeNames (themes : Array Theme) : Array String :=
  #["system"] ++ ((#["dark", "light"].filter (fun name => !(themes.any (·.name == name)))) ++
    themes.map (·.name)).qsort (· < ·)

private def terminalLight : IO Bool := do
  let background := (((← IO.getEnv "COLORFGBG").getD "").splitOn ";").getLast?
  return (background >>= String.toNat?).any (fun n => n == 7 || (9 <= n && n <= 15))

def appearanceTheme (name : String) : IO String := do
  match name.splitOn "/" with
  | [day, night] => return if ← terminalLight then day else night
  | _ => pure name

def loadTheme (themes : Array Theme) (setting : String) : IO Palette := do
  let name ← appearanceTheme setting
  if let some theme := themes.find? (·.name == name) then return theme.palette
  if name == "dark" || name == "light" || name == "system" then
    return bundledColors (name == "light" || name == "system" && (← terminalLight))
  throw (IO.userError s!"Theme not found: {name}")

def watchedTheme (dir : FilePath) (themes : Array Theme) (setting : String) : IO (Option (Theme × IO.FS.SystemTime)) := do
  let active ← appearanceTheme setting
  let some theme := themes.find? (fun t => t.name == active && t.path == dir / "themes" / (active ++ ".json")) |
    return none
  let stamp ← theme.path.metadata.toBaseIO
  return stamp.toOption.map fun metadata => (theme, metadata.modified)

def refreshTheme (theme : Theme) : IO (Option Theme) := do
  try
    let updated ← readTheme theme.path
    return if updated.name == theme.name then some updated else none
  catch _ => return none

def saveTheme (dir : FilePath) (name : String) : IO Unit :=
  Settings.setTheme dir name

end LeanPi.Tui
