/-
Ported from pi-powerline-footer 0.19.1.
Copyright (c) Nico Bailon

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import LeanPi.Extension
import LeanPi.Tui.Theme
import Std.Time.Zoned

namespace LeanPi.Powerline
open Lean System Tui
open Renderer (esc)
open Extension (EditorSnapshot EditorRows)

def package : String := PackageSource.powerline

private def field (value : Json) (key : String) : Json :=
  (value.getObjVal? key).toOption.getD .null

private def fields (value : Json) : List (String × Json) :=
  (value.getObj?).toOption.map (·.toList) |>.getD []

private def text (value : Json) : String := value.getStr?.toOption.getD ""

private def setting [FromJson α] (value : Json) (key : String) (fallback : α) : α :=
  (value.getObjValAs? α key).toOption.getD fallback

private partial def merge (base override : Json) : Json :=
  if base.getObj?.isOk && override.getObj?.isOk then
    (fields override).foldl (fun value (key, next) => value.setObjVal! key (merge (field value key) next)) base
  else override

private structure Preset where
  left : List String
  right : List String
  secondary : List String := []
  separator : String := "powerline-thin"
  thinking : Bool := false
  pathMode : String := "basename"
  pathLength : Nat := 40
  staged : Bool := true
  unstaged : Bool := true
  untracked : Bool := true
  seconds : Bool := false
  modelColor : String := "#d787af"
  pathColor : String := "#00afaf"
  cleanColor : String := "success"
  costColor : String := "text"
  deriving Inhabited

private def presets : List (String × Preset) := [
  ("default", {
    left := ["model", "thinking", "shell_mode", "path", "git", "queue", "context_pct", "cache_read", "cost"]
    right := [], secondary := ["extension_statuses"] }),
  ("minimal", {
    left := ["shell_mode", "path", "git"], right := ["context_pct"], separator := "slash"
    thinking := true, staged := false, unstaged := false, untracked := false
    modelColor := "text", pathColor := "text", cleanColor := "dim" }),
  ("compact", {
    left := ["model", "shell_mode", "git"], right := ["queue", "cost", "context_pct"], untracked := false }),
  ("full", {
    left := ["hostname", "model", "thinking", "shell_mode", "path", "git", "queue", "subagents"]
    right := ["token_in", "token_out", "cache_read", "cost", "context_pct", "time_spent", "time", "extension_statuses"]
    separator := "powerline", pathMode := "abbreviated", pathLength := 50 }),
  ("nerd", {
    left := ["hostname", "model", "thinking", "shell_mode", "path", "git", "queue", "session", "subagents"]
    right := ["token_in", "token_out", "cache_read", "cache_write", "cost", "context_pct", "context_total",
      "time_spent", "time", "extension_statuses"]
    separator := "powerline", pathMode := "abbreviated", pathLength := 60, seconds := true
    modelColor := "accent", pathColor := "success", costColor := "warning" }),
  ("ascii", {
    left := ["model", "shell_mode", "path", "git"], right := ["queue", "token_total", "cost", "context_pct"]
    separator := "ascii", thinking := true, pathMode := "abbreviated"
    modelColor := "text", pathColor := "text", cleanColor := "dim" })]

private def normalizePreset (name : String) : Option String :=
  let name := name.trimAscii.toString.toLower
  if presets.any (·.1 == name) then some name else none

private structure CustomItem where
  id : String
  statusKey : String
  position : String
  color : String
  label : String
  selfColorize : Bool
  hideWhenMissing : Bool
  exclude : Bool
  deriving Inhabited

private def customItems (value : Json) : Array CustomItem := Id.run do
  let entries := match value.getArr? with
    | .ok items => items.toList.map (fun item => (text (field item "id"), item))
    | .error _ => fields value
  let mut items : Array CustomItem := #[]
  for (key, entry) in entries do
    let id := key.trimAscii.toString
    if entry.getObj?.isOk && !id.isEmpty && id.toList.all (fun c =>
        c.toNat < 128 && (c.isAlphanum || c == '_' || c == '-')) then
      let str (key : String) := (text (field entry key)).trimAscii.toString
      let statusKey := str "statusKey"
      let position := text (field entry "position")
      let item := {
        id, statusKey := if statusKey.isEmpty then id else statusKey
        position := if ["left", "secondary"].contains position then position else "right"
        color := str "color", label := str "prefix", selfColorize := setting entry "selfColorize" false
        hideWhenMissing := setting entry "hideWhenMissing" true
        exclude := setting entry "excludeFromExtensionStatuses" true }
      items := if let some i := items.findIdx? (·.id == id) then items.set! i item else items.push item
  return items

private structure Config where
  name : String
  preset : Preset
  value : Json
  left : List String
  right : List String
  secondary : List String
  items : Array CustomItem
  below : Bool

private def parseConfig (value : Json) : Config := Id.run do
  let name := ((normalizePreset (text value)).or (normalizePreset (text (field value "preset")))).getD "default"
  let preset := (presets.lookup name).getD default
  let items := customItems (field value "customItems")
  let builtins := ["model", "shell_mode", "path", "git", "subagents", "queue", "token_in", "token_out", "token_total",
    "cost", "context_pct", "context_total", "time_spent", "time", "session", "hostname", "cache_read", "cache_write",
    "thinking", "extension_statuses"]
  let ids := builtins ++ items.toList.map (fun item => "custom:" ++ item.id)
  let segments (entries : Array Json) :=
    (entries.toList.map fun entry => (text entry).trimAscii.toString).filter (ids.contains ·)
  let disabled := segments (setting value "disabledSegments" #[])
  let mut placed := []
  let mut configured : List (String × List String) := []
  let rows := [("left", preset.left), ("right", preset.right), ("secondary", preset.secondary)]
  for (position, _) in rows do
    if let .ok entries := (field (field value "layout") position).getArr? then
      let mut row := []
      for id in segments entries do
        unless placed.contains id do
          placed := id :: placed
          row := id :: row
      configured := (position, row.reverse) :: configured
  let makeRow (position : String) (defaults : List String) :=
    let defaults := defaults ++ (items.toList.filterMap fun item =>
      if item.position == position then some ("custom:" ++ item.id) else none)
    ((configured.lookup position).getD (defaults.filter (!placed.contains ·))).filter (!disabled.contains ·)
  return {
    name, preset, value, items, left := makeRow "left" preset.left, right := makeRow "right" preset.right
    secondary := makeRow "secondary" preset.secondary
    below := (text (field value "placement")).trimAscii.toString.toLower == "below" }

private def Config.option [FromJson α] (config : Config) (segment key : String) (fallback : α) : α :=
  setting (field config.value segment) key fallback

private def Config.choice (config : Config) (segment key : String) (choices : List String)
    (fallback : String) : String :=
  let value := config.option segment key fallback
  if choices.contains value then value else fallback

private def reset := esc ++ "0m"
private def dot := " · "

private def color (palette : Palette) (name content : String) : String := Id.run do
  if content.isEmpty then return ""
  if name == "rainbow" then
    let colors := #["#b281d6", "#d787af", "#febc38", "#e4c00f", "#89d281", "#00afaf", "#178fb9", "#b281d6"]
    let mut index := 0
    let mut out := ""
    for c in content.toList do
      if c != ' ' && c != ':' then
        out := out ++ (hexFg (colors[index % colors.size]!)).getD ""
        index := index + 1
      out := out.push c
    return out ++ reset
  let code := if name.length == 7 then (hexFg name).getD (fg palette name) else fg palette name
  let code := if code.isEmpty then fg palette "text" else code
  return if code.isEmpty then content else code ++ content ++ reset

private def icon (nerd : Bool) (key : String) : String :=
  let icons := [
    ("model", "", ""), ("folder", "", "dir"), ("branch", "", "⎇"),
    ("git", "", "⎇"), ("github", "", "⎇"), ("gitlab", "", "⎇"),
    ("bitbucket", "", "⎇"), ("tokens", "", "⊛"), ("context", "", "◫"),
    ("time", "", "◷"), ("cache", "", "cache"), ("input", "", "in:"),
    ("output", "", "out:"), ("host", "", "host"), ("session", "", "id"),
    ("auto", "󰁨", "AC")]
  (icons.find? (·.1 == key)).map (fun (_, nf, ascii) => if nerd then nf else ascii) |>.getD ""

private def separator (nerd : Bool) (style : String) (right := false) : String :=
  match style with
  | "powerline" => if nerd then (if right then "" else "") else (if right then "<" else ">")
  | "slash" => "/"
  | "pipe" => "|"
  | "block" => if nerd then "█" else "#"
  | "none" => " "
  | "ascii" => if right then "<" else ">"
  | "dot" => if nerd then "·" else "."
  | "chevron" => if right then "‹" else "›"
  | "star" => "✦"
  | _ => if nerd then (if right then "" else "") else "|"

private def detectNerdFonts : IO Bool := do
  match ← IO.getEnv "POWERLINE_NERD_FONTS" with
  | some "1" => return true
  | some "0" => return false
  | _ =>
    if (← IO.getEnv "GHOSTTY_RESOURCES_DIR").any (!·.isEmpty) then return true
    let term := ((← IO.getEnv "TERM_PROGRAM").or (← IO.getEnv "TERM")).getD "" |>.toLower
    return ["iterm", "wezterm", "kitty", "ghostty", "alacritty", "kaku"].any fun name =>
      (term.splitOn name).length > 1

private def spaced (parts : List String) : String := String.intercalate " " (parts.filter (!·.isEmpty))

private def line (value : String) : String :=
  (Renderer.plain value).replace "\n" " "

private def decimal (n places : Nat) : String :=
  let scale := 10 ^ places
  let fraction := toString (n % scale)
  s!"{n / scale}." ++ String.ofList (List.replicate (places - fraction.length) '0') ++ fraction

private def tokens (n : Nat) : String :=
  if n < 1000 then toString n
  else if n < 10000 then decimal ((n + 50) / 100) 1 ++ "k"
  else if n < 1000000 then toString ((n + 500) / 1000) ++ "k"
  else if n < 10000000 then decimal ((n + 50000) / 100000) 1 ++ "M"
  else toString ((n + 500000) / 1000000) ++ "M"

private structure Git where
  branch : String := ""
  staged : Nat := 0
  unstaged : Nat := 0
  untracked : Nat := 0
  host : String := "branch"
  deriving Inhabited

private def Git.read (cwd : FilePath) (mode : String) (hostIcon : Bool) : IO Git := do
  let run (args : Array String) : IO String := do
    let result ← IO.Process.output {
      cmd := "git", args, cwd := some cwd, env := #[("GIT_OPTIONAL_LOCKS", some "0")] }
    return if result.exitCode == 0 then result.stdout.trimAsciiEnd.toString else ""
  let branch ← run #["symbolic-ref", "--quiet", "--short", "HEAD"]
  let branch ← if branch.isEmpty then do
    let sha ← run #["rev-parse", "--short", "HEAD"]
    pure (if sha.isEmpty then "" else sha ++ " (detached)")
  else pure branch
  if branch.isEmpty then return {}
  let mut git : Git := { branch }
  if mode == "full" then
    for entry in (← run #["-c", "core.fsmonitor=false", "status", "--porcelain"]).splitOn "\n" do
      match entry.toList with
      | '?' :: '?' :: _ => git := { git with untracked := git.untracked + 1 }
      | x :: y :: _ =>
        git := { git with staged := git.staged + (if x != ' ' && x != '?' then 1 else 0)
                          unstaged := git.unstaged + (if y != ' ' then 1 else 0) }
      | _ => pure ()
  if hostIcon then
    let remote ← run #["remote", "get-url", "origin"]
    if !remote.isEmpty then
      let host := (((remote.splitOn "://").getLast!.splitOn "/").head!.splitOn "@").getLast!
      let host := (host.splitOn ":").head!.toLower
      git := { git with host := ([( "github.com", "github"), ("gitlab.com", "gitlab"), ("bitbucket.org", "bitbucket")].find?
        (fun (domain, _) => host == domain || host.endsWith ("." ++ domain))).map Prod.snd |>.getD "git" }
  return git

private structure GitCache where
  key : Option (FilePath × String × Bool) := none
  git : Git := {}
  pending : Option (Task (Except IO.Error Git)) := none
  checked : Option Nat := none
  stale : Bool := false
  deriving Inhabited

private def GitCache.refresh (cache : GitCache) (cwd : FilePath) (mode : String) (hostIcon force : Bool)
    (now : Nat) : IO GitCache := do
  let key := some (cwd, mode, hostIcon)
  let mut cache := if cache.key == key then cache else { key }
  if let some task := cache.pending then
    if ← IO.hasFinished task then
      let git := (← IO.wait task).toOption.getD {}
      cache := { cache with pending := none, git, checked := some now }
  let stale := mode != "off" && (cache.stale || force || cache.checked.any (fun t => now - t >= 1000))
  if cache.pending.isNone && (stale || cache.checked.isNone) then
    let task ← IO.asTask (Git.read cwd mode hostIcon) (prio := .dedicated)
    return { cache with pending := some task, stale := false }
  return { cache with stale }

private structure Environment where
  nerd : Bool
  home : String
  host : String
  elapsed : Nat
  clock : Option Std.Time.PlainTime
  git : Git

private def thinkingLabel (level : String) : String :=
  match level with
  | "" => "off"
  | "minimal" => "min"
  | "medium" => "med"
  | _ => level

private def modelThinking (nerd : Bool) (level : String) : String :=
  let levels := [("minimal", "min", ""), ("low", "low", ""), ("medium", "med", ""),
    ("high", "high", ""), ("xhigh", "xhi", "")]
  (levels.find? (·.1 == level)).map (fun (_, label, icon) =>
    if nerd then icon ++ " " ++ label else "[" ++ label ++ "]") |>.getD ""

private def pathText (config : Config) (cwd : FilePath) (home : String) : String := Id.run do
  let mode := config.choice "path" "mode" ["basename", "abbreviated", "full"] config.preset.pathMode
  if mode == "basename" then return cwd.fileName.getD cwd.toString
  let mut path := cwd.toString
  if !home.isEmpty && path.startsWith home then path := "~" ++ (path.drop home.length).toString
  if path.startsWith "/work/" then path := (path.drop 6).toString
  let configured := (field (field config.value "path") "maxLength").getNum?.toOption
  let length := (configured.filter (fun n => n.toFloat > 0)).map (fun n => n.toFloat.toUInt64.toNat)
    |>.getD config.preset.pathLength
  if mode == "abbreviated" && path.length > length then
    return "…" ++ (if length == 1 then path else (path.takeEnd (length - 1)).toString)
  return path

private def statusValue (raw : String) (preserveAnsi : Bool := false) : String := Id.run do
  let mut value := raw
  -- Remove trailing separators and, for ordinary statuses, trailing SGR codes.
  repeat
    let trimmed := (value.dropEndWhile fun c => c.isWhitespace || c == '·' || c == '|').toString
    let parts := trimmed.splitOn esc
    let last := parts.getLast!
    if !preserveAnsi && parts.length > 1 && last.endsWith "m" &&
        (last.dropEnd 1).toString.toList.all (fun c => c.isDigit || c == ';') then
      value := String.intercalate esc (parts.dropLast)
    else return if Renderer.width trimmed > 0 then trimmed else ""

private def excluded (config : Config) (key : String) : Bool :=
  config.items.any (fun item => item.exclude && item.statusKey == key)

private def notification (value : String) : Bool := value.trimAsciiStart.toString.startsWith "["

private def twoDigits (n : Int) : String := (if n < 10 then "0" else "") ++ toString n

private def segment (config : Config) (env : Environment) (s : EditorSnapshot) (id : String) : String := Id.run do
  let preset := config.preset
  let tint := color s.palette
  let icon := icon env.nerd
  let showTokens (n : Nat) (icons : List String) :=
    if n == 0 then "" else tint "muted" (spaced (icons ++ [tokens n]))
  let u := s.usage
  match id with
  | "model" =>
    let name := if !s.modelName.isEmpty then s.modelName else if !s.modelId.isEmpty then s.modelId else "no-model"
    let name := if config.option "model" "display" "" == "qualified" && !s.modelId.isEmpty then
      if s.provider.isEmpty || s.modelId.startsWith (s.provider ++ "/") then s.modelId else s.provider ++ "/" ++ s.modelId
      else if name.startsWith "Claude " then (name.drop 7).toString else name
    let thinking := if config.option "model" "showThinkingLevel" preset.thinking && s.reasoning then
      modelThinking env.nerd s.thinking else ""
    return tint preset.modelColor (spaced [icon "model", line name] ++ (if thinking.isEmpty then "" else dot ++ thinking))
  | "thinking" =>
    let tone := match s.thinking with
      | "high" | "xhigh" | "max" => "rainbow"
      | "minimal" => "thinkingMinimal"
      | "low" => "thinkingLow"
      | "medium" => "thinkingMedium"
      | _ => "thinkingOff"
    return tint tone ("think:" ++ line (thinkingLabel s.thinking))
  | "path" => return tint preset.pathColor (spaced [icon "folder", line (pathText config s.cwd env.home)])
  | "git" =>
    let git := env.git
    let branchColor := if git.staged + git.unstaged + git.untracked > 0 then "warning" else preset.cleanColor
    let branch := config.option "git" "showBranch" true
    let flag (key tone marker : String) (count : Nat) (fallback : Bool) :=
      if count > 0 && config.option "git" key fallback then tint tone (marker ++ toString count) else ""
    let flags := spaced [
      flag "showUnstaged" "warning" "*" git.unstaged preset.unstaged,
      flag "showStaged" "success" "+" git.staged preset.staged,
      flag "showUntracked" "muted" "?" git.untracked preset.untracked]
    let label := if branch && !git.branch.isEmpty then tint branchColor (spaced [icon git.host, line git.branch])
      else if !branch && !flags.isEmpty then tint branchColor (icon "git") else ""
    return spaced [label, flags]
  | "token_in" => return showTokens u.input [icon "input"]
  | "token_out" => return showTokens u.output [icon "output"]
  | "token_total" => return showTokens (u.input + u.output + u.cacheRead + u.cacheWrite) [icon "tokens"]
  | "cache_write" => return showTokens u.cacheWrite [icon "cache", icon "output"]
  | "cache_read" =>
    if u.cacheRead == 0 then return ""
    let hitRate := (u.cacheRead * 100 + (u.input + u.cacheRead) / 2) / (u.input + u.cacheRead)
    let percent := s!"{hitRate}%"
    let values := spaced [icon "cache", icon "input", tokens u.cacheRead]
    return tint "muted" (match config.option "cache_read" "format" "" with
      | "percent" => spaced [icon "cache", percent]
      | "both" => s!"{values} ({percent})"
      | _ => values)
  | "cost" =>
    let reported := if u.cost.total > 0 then "$" ++ decimal ((u.cost.total * 100 + 0.5).toUInt64.toNat) 2 else ""
    let cost := if !s.subscription then reported else
      match config.option "cost" "subscriptionDisplay" "", reported.isEmpty with
      | "reported-cost", false => reported
      | "both", false => reported ++ " (sub)"
      | _, _ => "(sub)"
    return tint preset.costColor cost
  | "context_pct" =>
    if s.statuses.any (·.1 == "compact-policy") then return ""
    let percentOnly := config.option "context" "format" "" == "percent"
    let auto := if s.autoCompact then " " ++ icon "auto" else ""
    let approx := if s.contextApproximate then "~" else ""
    let window := s.contextWindow
    let (content, tone) := match s.contextTokens with
      | none => (if percentOnly then "?" else s!"?/{tokens window}{auto}", "dim")
      | some count =>
        let round (scale : Nat) := (count * scale + window / 2) / window
        let content := if percentOnly then s!"{approx}{round 100}%"
          else s!"{approx}{tokens count}/{tokens window} ({decimal (round 1000) 1}%){auto}"
        let tone := if window > 0 && count * 100 > 90 * window then "error"
          else if window > 0 && count * 100 > 70 * window then "warning" else "dim"
        (content, tone)
    return if percentOnly then tint tone content else spaced [icon "context", tint tone content]
  | "context_total" =>
    return if s.contextWindow == 0 || s.statuses.any (·.1 == "compact-policy") then ""
      else tint "dim" (spaced [icon "context", tokens s.contextWindow])
  | "time_spent" =>
    if env.elapsed < 1 then return ""
    let minutes := env.elapsed / 60
    let duration := if minutes >= 60 then s!"{minutes / 60}h{minutes % 60}m"
      else if minutes > 0 then s!"{minutes}m{env.elapsed % 60}s" else s!"{env.elapsed}s"
    return spaced [icon "time", duration]
  | "time" =>
    let some clock := env.clock | return ""
    let hour := clock.hour.val
    let twelve := config.option "time" "format" "" == "12h"
    let suffix := if twelve then (if hour < 12 then "am" else "pm") else ""
    let hour := if twelve then ((hour + 11) % 12) + 1 else hour
    let seconds := if config.option "time" "showSeconds" preset.seconds then ":" ++ twoDigits clock.second.val else ""
    return spaced [icon "time", s!"{hour}:{twoDigits clock.minute.val}{seconds}{suffix}"]
  | "session" =>
    let name := if !s.sessionName.trimAscii.isEmpty then s.sessionName
      else if s.sessionId.isEmpty then "new" else (s.sessionId.take 8).toString
    return spaced [icon "session", line name]
  | "hostname" => return spaced [icon "host", env.host]
  | "extension_statuses" =>
    return String.intercalate dot (s.statuses.toList.filterMap fun (key, raw) =>
      if excluded config key || notification raw then none else
        let content := statusValue raw
        if content.isEmpty then none else some (reset ++ content ++ reset))
  | _ =>
    let some item := config.items.find? (fun item => id == "custom:" ++ item.id) | return ""
    let raw := (s.statuses.find? (·.1 == item.statusKey)).map Prod.snd |>.getD ""
    let content := statusValue raw item.selfColorize
    let label := line item.label
    if content.isEmpty then return if item.hideWhenMissing then "" else if label.isEmpty then item.id else label
    let content := (if label.isEmpty then "" else label ++ dot) ++ content
    return (if item.selfColorize || item.color.isEmpty then content else tint item.color content) ++ reset

private def fit (parts : List String) (columns separatorWidth : Nat) : List String × List String := Id.run do
  let mut room := columns
  let mut fitted := []
  let mut remaining := parts
  for part in parts do
    let need := Renderer.width part + (if fitted.isEmpty then 0 else separatorWidth)
    if need > room then break
    fitted := part :: fitted
    room := room - need
    remaining := remaining.drop 1
  return (fitted.reverse, remaining)

private def render (config : Config) (env : Environment) (s : EditorSnapshot) : EditorRows :=
  let style := (text (field config.value "separator")).trimAscii.toString.toLower
  let style := if ["powerline", "powerline-thin", "slash", "pipe", "block", "none", "ascii", "dot",
      "chevron", "star"].contains style then style else config.preset.separator
  let leftSep := separator env.nerd style
  let rightSep := separator env.nerd style true
  let sepWidth := Renderer.width leftSep + 2
  let body (sep : String) (parts : List String) :=
    String.intercalate (" " ++ esc ++ "38;5;244m" ++ sep ++ reset ++ " ") parts
  let parts (ids : List String) := (ids.map (segment config env s)).filter (!·.isEmpty)
  let (left, overflowLeft) := fit (parts config.left) (s.columns - 2) sepWidth
  let left := body leftSep left
  let right := parts config.right
  let (right, overflowRight) := if overflowLeft.isEmpty then
      fit right (s.columns - Renderer.width left - (if left.isEmpty then 2 else 3)) sepWidth
    else ([], right)
  let right := body rightSep right
  let spaces := String.ofList (List.replicate (s.columns - Renderer.width left - Renderer.width right - 2) ' ')
  let primary := if right.isEmpty then
      if left.isEmpty then #[] else #[" " ++ left ++ reset ++ " "]
    else #[" " ++ left ++ spaces ++ right ++ reset ++ " "]
  let secondary := (fit (overflowLeft ++ overflowRight ++ parts config.secondary) (s.columns - 2) sepWidth).1
  let secondary := if secondary.isEmpty then #[] else #[" " ++ body leftSep secondary ++ reset ++ " "]
  let notifications := s.statuses.filterMap fun (key, value) =>
    let content := " " ++ value ++ reset
    if !excluded config key && notification value && Renderer.width content <= s.columns then some content else none
  if config.below then { above := notifications, below := primary ++ secondary }
  else { above := notifications ++ primary, below := secondary }

def create (paths : Resources.Paths) : IO Extension := do
  let project := (paths.project.getObjVal? "powerline").toOption
  let global := field paths.global "powerline"
  let config ← IO.mkRef (parseConfig ((project.map (merge global)).getD global))
  let enabled ← IO.mkRef true
  let git ← IO.mkRef ({} : GitCache)
  let clock ← IO.mkRef (none : Option (Nat × Option Std.Time.PlainTime))
  let readClock (now : Nat) : IO (Option Std.Time.PlainTime) := do
    if let some (sampled, time) ← clock.get then
      if now - sampled < 1000 then return time
    let time ← try some <$> Std.Time.PlainTime.now catch _ => pure none
    clock.set (some (now, time))
    return time
  let started ← IO.monoMsNow
  let nerd ← detectNerdFonts
  let home := ((← Settings.userHome).map FilePath.toString).getD ""
  let host ← try
    let output ← IO.Process.output { cmd := "hostname" }
    pure (line (output.stdout.trimAscii.toString.splitOn ".").head!)
    catch _ => pure ""
  let dir := if project.isSome then paths.cwd / ".pi" else paths.dir
  let persist (update : Json → Json) (message : String) (ctx : Extension.CommandContext) := do
    let saved ← (Settings.updateSettings dir fun settings =>
      .ok (settings.setObjVal! "powerline" (update (field settings "powerline")))).toBaseIO
    ctx.showMessage (if saved.isOk then message else message ++ " (not persisted; check settings.json)")
  let command : Extension.Command := {
    name := "powerline", description := "Configure powerline status (toggle, preset, placement)"
    run := fun args ctx => do
      let args := args.trimAscii.toString.toLower
      let current ← config.get
      if args.isEmpty then
        let next := !(← enabled.get)
        enabled.set next
        ctx.showMessage (if next then "Powerline enabled" else "Powerline disabled")
      else if let some preset := normalizePreset args then
        let next (value : Json) := if value.getObj?.isOk then value.setObjVal! "preset" (toJson preset) else toJson preset
        config.set (parseConfig (next current.value))
        persist next s!"Preset set to: {preset}" ctx
      else
        let words := args.toList.foldl (fun out c => out.push (if c.isWhitespace then ' ' else c)) ""
        let words := (words.splitOn " ").filter (!·.isEmpty)
        let placement := match words with
          | ["placement", "above"] => some "above"
          | ["placement", "below"] => some "below"
          | ["placement"] | ["placement", "toggle"] => some (if current.below then "above" else "below")
          | _ => none
        if let some placement := placement then
          let next (value : Json) :=
            let value := if value.getObj?.isOk then value else Json.mkObj [("preset", toJson current.name)]
            value.setObjVal! "placement" (toJson placement)
          config.set (parseConfig (next current.value))
          persist next s!"Powerline placement set to: {placement}" ctx
        else ctx.showMessage ("Available presets: " ++ String.intercalate ", " (presets.map Prod.fst)) }
  return {
    name := "pi-powerline-footer"
    commands := #[command]
    prepareEditor := fun cwd force => do
      unless ← enabled.get do return none
      let config ← config.get
      let ids := config.left ++ config.right ++ config.secondary
      let now ← IO.monoMsNow
      let time ← if ids.contains "time" then readClock now else pure none
      let git ← if ids.contains "git" && [
          config.option "git" "showBranch" true, config.option "git" "showStaged" config.preset.staged,
          config.option "git" "showUnstaged" config.preset.unstaged, config.option "git" "showUntracked" config.preset.untracked
        ].contains true then
          let mode := config.choice "git" "polling" ["full", "branch", "off"] "full"
          let cache ← (← git.get).refresh cwd mode (config.option "git" "hostIcon" false) force now
          git.set cache
          pure cache.git
        else pure {}
      return some (render config { nerd, home, host, elapsed := (now - started) / 1000, clock := time, git })
  }

end LeanPi.Powerline
