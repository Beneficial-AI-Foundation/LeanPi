import Lean.Data.Json
import SubVerso.Compat
import SubVerso.Highlighting
import SubVerso.Module
import VersoSlides
import CODE.LeanPi.AuditCanary
import CODE.LeanPi.Auth
import CODE.LeanPi.Guard
import CODE.LeanPi.Interactive
import CODE.LeanPi.Lifecycle
import PROOF.LeanPiProofs.Code.LifecycleTheorems
import PROOF.LeanPiProofs.Code.LifecycleTraces
import CODE.LeanPi.Lock
import PROOF.LeanPiProofs.Code.LockTheorems
import CODE.LeanPi.PackageSource
import CODE.LeanPi.Session
import CODE.LeanPi.Settings
import CODE.LeanPi.Tools.Bash
import CODE.LeanPi.Transcript
import PROOF.LeanPiProofs.Code.TranscriptTheorems
import CODE.LeanPi.Types

open Lean (Name Json FileMap)
open SubVerso.Highlighting
open SubVerso.Module
open VersoSlides
open LeanPi

namespace LeanPiSlidesData

structure DeclSlice where
  declName : Name
  part : String := "full"
  docstrings : Bool := false
deriving Repr, Inhabited

structure SlideDeclSource where
  moduleName : String
  repoPath : String
  declarations : Array DeclSlice
deriving Repr, Inhabited

structure SlideDeclCardSpec where
  id : String
  kind : String
  title : String
  provenance : String
  metaLabel : String
  cardHintSuffix : String := "hover for types"
  sources : Array SlideDeclSource
deriving Repr, Inhabited

structure LoadedDeclCard where
  code : Highlighted
  lineSummary : String
deriving Inhabited

def slideDeclCards : Array SlideDeclCardSpec := #[
  { id := "lifecycle"
    kind := "Theorem"
    title := "ack, Alternates, and real_settled_once"
    provenance := "Theorems"
    metaLabel := "Axioms: [propext, Quot.sound]"
    sources := #[
      { moduleName := "SPEC.LeanPiSpec.Definitions.Runtime.Lifecycle"
        repoPath := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Runtime/Lifecycle.lean"
        declarations := #[
          { declName := ``LeanPi.Lifecycle.ack },
          { declName := ``LeanPi.Lifecycle.Alternates }
        ] },
      { moduleName := "PROOF.LeanPiProofs.Code.LifecycleTheorems"
        repoPath := "SRC/LEAN/PROOF/LeanPiProofs/Code/LifecycleTheorems.lean"
        declarations := #[{ declName := ``LeanPi.Lifecycle.real_settled_once, part := "signature" }] }
    ] }
]

/-- Keep a character interval `[start, stop)` of a SubVerso `Highlighted` tree while
retaining all token hover metadata and variable bindings. -/
private partial def window (hl : Highlighted) (start stop : Nat) : Highlighted :=
  if stop <= start then .empty else
  match hl with
  | .text s => .text <| SubVerso.Compat.String.take
      (SubVerso.Compat.String.drop s start) (stop - start)
  | .unparsed s => .unparsed <| SubVerso.Compat.String.take
      (SubVerso.Compat.String.drop s start) (stop - start)
  | .token tok =>
      let text := SubVerso.Compat.String.take
        (SubVerso.Compat.String.drop tok.content start) (stop - start)
      if text.isEmpty then .empty else .token { tok with content := text }
  | .point .. => .empty
  | .span info content =>
      let kept := window content start stop
      if kept.isEmpty then .empty else .span info kept
  | .tactics info first last content =>
      let kept := window content start stop
      if kept.isEmpty then .empty else .tactics info first last kept
  | .seq children => Id.run do
      let mut offset := 0
      let mut out := #[]
      for child in children do
        let width := child.toString.length
        if (width == 0 && start <= offset && offset < stop) ||
            (offset < stop && start < offset + width) then
          out := out.push (window child (start - offset) (stop - offset))
        offset := offset + width
      return .seq out

private def sourceLeaf (expected : String) (identifier : Bool) :
    StateT (List Char) (Except String) String := do
  if expected.isEmpty then return ""
  let mut out := ""
  for c in expected.toList do
    let mut remaining ← get
    if identifier then
      while remaining.head? != some c &&
          (remaining.head? == some '«' || remaining.head? == some '»') do
        out := out.push remaining.head!
        remaining := remaining.tail!
    match remaining with
    | actual :: rest =>
      unless actual == c do
        throw s!"Source token mismatch: expected '{c}', found '{actual}'"
      out := out.push actual
      set rest
    | [] => throw "Source ended before the highlighted declaration"
  if identifier then
    while (← get).head? == some '»' do
      out := out.push '»'
      modify List.tail!
  return out

private partial def sourceTokens : Highlighted → StateT (List Char) (Except String) Highlighted
  | .text s => .text <$> sourceLeaf s false
  | .unparsed s => .unparsed <$> sourceLeaf s false
  | .token tok => do
    let content ← sourceLeaf tok.content true
    return .token { tok with content }
  | .point .. => pure .empty
  | .span info content => .span info <$> sourceTokens content
  | .tactics info first last content => .tactics info first last <$> sourceTokens content
  | .seq children => .seq <$> children.mapM sourceTokens

private def sourceSpelling (source : String) (hl : Highlighted) : Except String Highlighted := do
  let (result, rest) ← (sourceTokens hl).run source.toList
  unless rest.isEmpty do throw "Source extends beyond the highlighted declaration"
  unless result.toString == source do throw "Restored declaration source does not match"
  return result

/-- Locate the declaration's leading docstring end and first top-level `:=`, `where`, or `|`. -/
private def boundaries (source : String) : Nat × Option Nat := Id.run do
  let chars := source.toList.toArray
  let mut depth := 0
  let mut comments := 0
  let mut lineComment := false
  let mut quoted := false
  let mut escaped := false
  let mut skipNext := false
  let mut atLineStart := true
  let mut firstCommentIsDoc := false
  let mut docEnd := 0
  for i in [:chars.size] do
    if skipNext then
      skipNext := false
      continue
    let c := chars[i]!
    let next := chars[i + 1]?.getD '\x00'
    if comments > 0 then
      if c == '/' && next == '-' then
        comments := comments + 1
        skipNext := true
      else if c == '-' && next == '/' then
        comments := comments - 1
        skipNext := true
        if comments == 0 && firstCommentIsDoc then
          docEnd := i + 2
          firstCommentIsDoc := false
      continue
    if lineComment then
      if c == '\n' then
        lineComment := false
        atLineStart := true
      continue
    if quoted then
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false
      continue
    if c == '/' && next == '-' then
      firstCommentIsDoc := docEnd == 0 && atLineStart && chars[i + 2]?.getD '\x00' == '-'
      comments := 1
      skipNext := true
      continue
    if c == '-' && next == '-' then
      lineComment := true
      skipNext := true
      continue
    if c == '"' then
      quoted := true
      atLineStart := false
      continue
    if c == '(' || c == '[' || c == '{' then depth := depth + 1
    else if c == ')' || c == ']' || c == '}' then depth := depth - 1
    if depth == 0 then
      if c == ':' && next == '=' then return (docEnd, some i)
      if c == '|' && atLineStart then return (docEnd, some i)
      if c == 'w' && chars[i + 1]?.getD '\x00' == 'h' &&
          chars[i + 2]?.getD '\x00' == 'e' && chars[i + 3]?.getD '\x00' == 'r' &&
          chars[i + 4]?.getD '\x00' == 'e' &&
          (i == 0 || (chars[i - 1]!).isWhitespace) &&
          (chars[i + 5]?.getD ' ').isWhitespace then
        return (docEnd, some i)
    if c == '\n' then atLineStart := true
    else if !c.isWhitespace then atLineStart := false
  return (docEnd, none)

private def countNewlines (s : String) : Nat :=
  s.toList.foldl (init := 0) fun acc c => if c == '\n' then acc + 1 else acc

private def declarationWindow (name : Name) (part : String) (docstrings : Bool)
    (hl : Highlighted) : Except String (Highlighted × Nat × Nat) := do
  let source := hl.toString
  let (docEnd, signatureEnd?) := boundaries source
  let start := if docstrings then 0 else docEnd
  let (first, last) ← match part with
    | "full" => pure (start, source.length)
    | "signature" => pure (start, signatureEnd?.getD source.length)
    | other => throw s!"Unknown part '{other}' for {name}; expected full or signature"
  let selected := SubVerso.Compat.String.take
    (SubVerso.Compat.String.drop source first) (last - first)
  let leftTrim := (selected.takeWhile Char.isWhitespace).toString.length
  let trimmed := selected.trimAscii.toString
  if trimmed.isEmpty then throw s!"No {part} source found for {name}"
  let beginAt := first + leftTrim
  let result := window hl beginAt (beginAt + trimmed.length)
  unless result.toString == trimmed do
    throw s!"Highlighted source range mismatch for {name} ({part})"
  let startLineOffset := countNewlines (SubVerso.Compat.String.take source beginAt)
  let spanLines := countNewlines trimmed
  return (result, startLineOffset, spanLines)

private def resolveProjectDirs : IO (System.FilePath × System.FilePath) := do
  if (← ("lakefile.toml" : System.FilePath).pathExists) &&
      (← (".." / "SRC" / "LEAN" / "CODE" : System.FilePath).pathExists) then
    return (".", "..")
  if (← ("docs" / "lakefile.toml" : System.FilePath).pathExists) &&
      (← ("SRC" / "LEAN" / "CODE" : System.FilePath).pathExists) then
    return ("docs", ".")
  throw <| IO.userError "Cannot locate docs/lakefile.toml and SRC/LEAN/CODE/ from current working directory"

private def highlightedJsonPath (docsDir : System.FilePath) (mod : String) : System.FilePath :=
  let base := docsDir / ".lake" / "build" / "highlighted"
  (mod.splitOn ".").foldl (init := base) (· / ·) |>.addExtension "json"

private def buildHighlightedFacet (docsDir : System.FilePath) (mod : String) : IO Unit := do
  let toolchain := (← IO.FS.readFile (docsDir / "lean-toolchain")).trimAscii.toString
  let lakeVars :=
    #["LAKE", "LAKE_HOME", "LAKE_PKG_URL_MAP",
      "LEAN_SYSROOT", "LEAN_AR", "LEAN_PATH", "LEAN_SRC_PATH",
      "LEAN", "ELAN", "ELAN_HOME", "LEAN_GITHASH",
      "ELAN_TOOLCHAIN", "DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"]
  let env := lakeVars.map (·, none) ++ #[("LAKE_RESTORE_ARTIFACTS", some "true")]
  let runLake (args : Array String) : IO Unit := do
    let res ← IO.Process.output { cmd := "elan", args, cwd := docsDir, env }
    unless res.exitCode == 0 do
      throw <| IO.userError
        s!"Failed building SubVerso highlighted facet for {mod} (exit {res.exitCode}):\n{res.stderr}\n{res.stdout}"
  let lockFile ← IO.FS.Handle.mk (docsDir / "lean-toolchain") .read
  lockFile.lock (exclusive := true)
  try
    runLake #["run", "--install", toolchain, "lake", "build", "subverso-extract-mod"]
    runLake #["run", "--install", toolchain, "lake", "build", "+" ++ mod ++ ":highlighted"]
  finally
    lockFile.unlock

private def readModuleItems (jsonFile : System.FilePath) : IO (Array ModuleItem) := do
  let raw ← IO.FS.readFile jsonFile
  let json ← match Json.parse raw with
    | .ok j => pure j
    | .error err => throw <| IO.userError s!"Invalid SubVerso JSON in {jsonFile}: {err}"
  match Module.fromJson? json with
  | .ok m => pure m.items
  | .error err => throw <| IO.userError s!"Cannot decode SubVerso Module in {jsonFile}: {err}"

private def extractVerifiedDeclSlice (original : String) (items : Array ModuleItem)
    (slice : DeclSlice) : Except String (Highlighted × Nat × Nat) := do
  let hits := items.filter (·.defines.contains slice.declName)
  unless hits.size == 1 do
    throw s!"Expected one SubVerso command for {slice.declName}, found {hits.size}"
  let item := hits[0]!
  let some (first, last) := item.range
    | throw s!"No source range recorded for {slice.declName}"
  let positions := FileMap.ofString original
  let source := (SubVerso.Compat.String.Pos.extract original
    (positions.ofPosition first) (positions.ofPosition last)).trimAscii.toString
  let normalized := item.code.toString
  let leftTrim := (normalized.takeWhile Char.isWhitespace).toString.length
  let trimmed := normalized.trimAscii.toString
  let trimmedCode := window item.code leftTrim (leftTrim + trimmed.length)
  let verifiedCode ←
    if trimmedCode.toString == source then
      pure trimmedCode
    else
      sourceSpelling source trimmedCode
  let (hl, startOff, spanLines) ←
    declarationWindow slice.declName slice.part slice.docstrings verifiedCode
  let startLine := first.line + startOff
  let endLine := startLine + spanLines
  unless endLine <= last.line do
    throw s!"Computed line range {startLine}-{endLine} exceeds declaration range {first.line}-{last.line} for {slice.declName}"
  return (hl, startLine, endLine)

private def formatLineRange (startLine endLine : Nat) : String :=
  if startLine == endLine then s!"{startLine}" else s!"{startLine}-{endLine}"

/-- Load SubVerso-highlighted Lean declarations for a slide card. Always asks Lake to check
the `:highlighted` facet, which tracks the module's own source and `.olean` (hover text from an
imported docstring can stay stale in a warm local build; the Pages workflow rebuilds after any Lean source change),
checks every highlighted token against the live source file under `SRC/LEAN/`, and
derives the displayed line ranges from the verified positions. -/
def loadVerifiedDeclCard (spec : SlideDeclCardSpec) : IO LoadedDeclCard := do
  let (docsDir, repoDir) ← resolveProjectDirs
  let mut combined : Array Highlighted := #[]
  let mut summaries : Array String := #[]
  for source in spec.sources do
    let sourceFile := repoDir / source.repoPath
    unless (← sourceFile.pathExists) do
      throw <| IO.userError s!"Slide declaration source file not found: {sourceFile}"
    let original ← IO.FS.readFile sourceFile
    buildHighlightedFacet docsDir source.moduleName
    let items ← readModuleItems (highlightedJsonPath docsDir source.moduleName)
    let slices ← match source.declarations.mapM (extractVerifiedDeclSlice original items) with
      | .ok res => pure res
      | .error err => throw <| IO.userError s!"Slide card '{spec.id}' ({source.repoPath}): {err}"
    let mut ranges : Array String := #[]
    for (hl, startLine, endLine) in slices do
      if !combined.isEmpty then
        combined := combined.push (.text "\n\n")
      combined := combined.push hl
      ranges := ranges.push (formatLineRange startLine endLine)
    let shortFile := (source.repoPath.splitOn "/").getLast!
    summaries := summaries.push s!"{shortFile} {", ".intercalate ranges.toList}"
  return { code := .seq combined, lineSummary := " · ".intercalate summaries.toList }

def verifyAllSlideDecls : IO Unit := do
  for spec in slideDeclCards do
    let _ ← loadVerifiedDeclCard spec

#eval verifyAllSlideDecls

/-! ## Compile-time elaboration checks against imported `LeanPi.*` declarations on `main` -/
section ElaboratedChecks

example (t a k : Bool) (d : Option String) (a' : Bool) :
    Guard.checkGate t a k d a' = .ok () ↔
      t = false ∧ a = false ∧ k = true ∧ d = none ∧ a' = false :=
  Guard.checkGate_ok t a k d a'

example (os : List (Option String)) :
    Guard.firstDenial (m := Id) (os.map pure) = none ↔ ∀ o ∈ os, o = none :=
  Guard.firstDenial_none os

example {ε : Type} (root : System.FilePath) (raw : Except ε Lean.Json) :
    Settings.projectInputs false root raw = .ok none :=
  Settings.projectInputs_untrusted root raw

example : True := by
  let _ := @Settings.mintAccess_untrusted.{0}
  let _ := @Session.insert_wellFormed
  let _ := @Session.activeEntries_fuel
  let _ := @Session.projectEntries_split
  let _ := @Session.visibleEntries_split
  let _ := @Session.projectEntries_noAnchor
  let _ := @Lifecycle.real_runBegin_single
  let _ := @Lifecycle.real_start_single
  let _ := @Lifecycle.real_abort_stops_run
  let _ := @Lifecycle.real_interrupt_clears
  let _ := @Lifecycle.real_conservation
  let _ := @Lifecycle.real_record_held
  let _ := @Lifecycle.real_settled_after_flush
  let _ := @Lifecycle.real_continue_delivers
  let _ := @Lifecycle.real_compactEnd_own
  let _ := @Interactive.refusedWhileRunning
  trivial

example (raw : String) :
    (∀ g, PackageSource.parse raw = .ok (.git g) →
      g.segments.all PackageSource.validPart = true ∧ g.path = "/".intercalate g.segments ∧
      (g.repo.startsWith "https://" ∨ g.repo.startsWith "http://" ∨ g.repo.startsWith "ssh://" ∨
        g.repo.startsWith "git://" ∨ g.repo.startsWith "file://" ∨ g.repo.startsWith "git@") ∧
      ∀ r, g.ref = some r → r.startsWith "-" = false) ∧
    (∀ s n v, PackageSource.parse raw = .ok (.npm s n v) →
      s.isEmpty = false ∧ s.startsWith "-" = false) :=
  PackageSource.parse_safe raw

example {a b : List (String × String × String)} {provider : String}
    (h : (a.map (·.1) ++ b.map (·.1)).all
      (fun q => q == provider || decide (Auth.rawLookup b q = Auth.rawLookup a q)) = true) :
    ∀ q, q ≠ provider → Auth.rawLookup b q = Auth.rawLookup a q :=
  Auth.siblings_of_check h

example (now : Nat) (messages : Array Message)
    (h : ∀ m ∈ messages.toList, Transcript.DistinctCalls m) :
    Transcript.Paired (Transcript.closePending now messages).toList :=
  Transcript.closePending_paired now messages h

example (now : Nat) (messages : Array Message) :
    (Transcript.closePending now messages).toList.filter (!Transcript.isResult ·) =
      messages.toList.filter Transcript.kept :=
  Transcript.closePending_kept now messages

example {α β : Type} (s : Lifecycle.LifecycleState α β) (ho : s.owed = 0)
    (es : List (Lifecycle.Event α β)) (hn : .abandon ∉ es) :
    Lifecycle.Alternates s.busy
      ((Lifecycle.trace .real s es).2.filterMap (Lifecycle.ack ∘ Prod.snd)) :=
  Lifecycle.real_settled_once s ho es hn

example {α β : Type} {s : Lifecycle.LifecycleState α β}
    (h : Lifecycle.Reachable .real s) :
    ¬ (s.busy = true ∧ s.manual = true) :=
  Lifecycle.real_exclusion h

example : (Lock.lockStep .real .config Lock.LockClient.init .begin).2 = .mkdir ∧
    (Lock.lockStep .real .auth Lock.LockClient.init .begin).2 = .mkdir :=
  ⟨rfl, rfl⟩

example : True := by
  let _ := @Lock.real_acts_after_mkdir
  let _ := @Lock.real_commit_after_verify
  let _ := @Lock.releaseRemove_after_check
  let _ := @Lock.removeStale_after_stale_stat
  let _ := @Lock.config_attempts_le
  let _ := @Lock.real_auth_touch_when_due
  trivial

end ElaboratedChecks

end LeanPiSlidesData

set_option verso.code.warnLineLength 500

#doc (Slides) "LeanPi Verification" =>

# LeanPi Verification: an AI-built Lean 4 port of Pi 1.5.2 (WIP)

```html
<figure class="lp-diagram">
  <div class="lp-diagram-scroll">
    <svg viewBox="0 0 1184 516" role="img" aria-labelledby="s1-harness-title s1-harness-desc" xmlns="http://www.w3.org/2000/svg">
      <title id="s1-harness-title">LeanPi harness turn loop and WIP caution</title>
      <desc id="s1-harness-desc">LeanPi is an AI-built, work-in-progress Lean 4.35.0 port of the Pi 1.5.2 coding agent that shares ~/.pi/agent files with Node.js Pi and verifies pure functions, witnesses, and step kernels inside an IO harness.</desc>
      <defs>
        <marker id="s1-arrow" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#475569"/>
        </marker>
        <marker id="s1-arrow-accent" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#075985"/>
        </marker>
        <marker id="s1-arrow-link" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#1d4ed8"/>
        </marker>
      </defs>

      <rect width="1184" height="516" rx="6" fill="#ffffff"/>

      <!-- Top status & caution strip -->
      <rect x="24" y="16" width="356" height="44" rx="6" fill="#fffbeb" stroke="#d97706" stroke-width="1.2"/>
      <rect x="36" y="26" width="60" height="24" rx="3" fill="#fef3c7" stroke="#d97706" stroke-width="0.8"/>
      <text x="66" y="42" fill="#92400e" font-size="9.5" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">CAUTION</text>
      <text x="238" y="43" fill="#78350f" font-size="12.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">AI-built port · work in progress</text>

      <rect x="400" y="16" width="384" height="44" rx="6" fill="#f8fafc" stroke="#64748b" stroke-width="1" stroke-dasharray="4,3"/>
      <rect x="412" y="26" width="76" height="24" rx="3" fill="#ffffff" stroke="#94a3b8" stroke-width="0.8"/>
      <text x="450" y="42" fill="#475569" font-size="9.5" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PARITY GAP</text>
      <text x="636" y="43" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">No TS/JS extensions · partial Powerline &amp; RPC</text>

      <rect x="804" y="16" width="356" height="44" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.2"/>
      <rect x="816" y="26" width="76" height="24" rx="3" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="854" y="42" fill="#075985" font-size="9.5" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">WHY LEAN 4</text>
      <text x="1026" y="43" fill="#0f172a" font-size="11" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Theorems cover pure functions in the binary</text>

      <!-- Zones -->
      <rect x="24" y="80" width="836" height="372" rx="8" fill="rgba(15,23,42,0.02)" stroke="#cbd5e1" stroke-width="1"/>
      <rect x="44" y="72" width="236" height="16" rx="2" fill="#ffffff"/>
      <text x="162" y="84" fill="#475569" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.1em">LEANPI BINARY (LEAN 4.35.0)</text>

      <rect x="896" y="80" width="264" height="372" rx="8" fill="rgba(15,23,42,0.02)" stroke="#94a3b8" stroke-width="1" stroke-dasharray="5,4"/>
      <rect x="916" y="72" width="224" height="16" rx="2" fill="#ffffff"/>
      <text x="1028" y="84" fill="#475569" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.1em">SHARED DISK &amp; NODE.JS PI</text>

      <!-- Connectors -->
      <line x1="248" y1="172" x2="320" y2="172" stroke="#075985" stroke-width="1.2" marker-end="url(#s1-arrow-accent)"/>
      <rect x="256" y="148" width="56" height="16" rx="2" fill="#ffffff"/>
      <text x="284" y="160" fill="#075985" font-size="9.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.06em">PROMPT</text>

      <line x1="148" y1="220" x2="148" y2="304" stroke="#075985" stroke-width="1.2" marker-end="url(#s1-arrow-accent)"/>
      <rect x="156" y="252" width="60" height="16" rx="2" fill="#ffffff"/>
      <text x="186" y="264" fill="#075985" font-size="9.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.06em">EVENTS</text>

      <line x1="544" y1="172" x2="616" y2="172" stroke="#1d4ed8" stroke-width="1.2" marker-end="url(#s1-arrow-link)"/>
      <rect x="552" y="148" width="56" height="16" rx="2" fill="#ffffff"/>
      <text x="580" y="160" fill="#1d4ed8" font-size="9.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.06em">PAIRED</text>

      <line x1="728" y1="220" x2="728" y2="304" stroke="#475569" stroke-width="1.2" marker-end="url(#s1-arrow)"/>
      <rect x="736" y="252" width="52" height="16" rx="2" fill="#ffffff"/>
      <text x="762" y="264" fill="#475569" font-size="9.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.06em">CALLS</text>

      <line x1="616" y1="352" x2="544" y2="352" stroke="#075985" stroke-width="1.2" marker-end="url(#s1-arrow-accent)"/>
      <rect x="548" y="328" width="64" height="16" rx="2" fill="#ffffff"/>
      <text x="580" y="340" fill="#075985" font-size="9.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.06em">RESULTS</text>

      <line x1="432" y1="304" x2="432" y2="220" stroke="#475569" stroke-width="1" stroke-dasharray="5,4" marker-end="url(#s1-arrow)"/>
      <rect x="440" y="252" width="44" height="16" rx="2" fill="#ffffff"/>
      <text x="462" y="264" fill="#475569" font-size="9.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.06em">NEXT</text>

      <path d="M 836,336 H 872 Q 880,336 880,328 V 192 Q 880,184 888,184 H 920" fill="none" stroke="#075985" stroke-width="1.2" marker-end="url(#s1-arrow-accent)"/>
      <rect x="888" y="248" width="28" height="16" rx="2" fill="#ffffff"/>
      <text x="902" y="260" fill="#075985" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">IO</text>

      <line x1="1028" y1="316" x2="1028" y2="236" stroke="#475569" stroke-width="1" stroke-dasharray="5,4" marker-end="url(#s1-arrow)"/>
      <rect x="1036" y="268" width="76" height="16" rx="2" fill="#ffffff"/>
      <text x="1074" y="280" fill="#475569" font-size="9.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.06em">CONTENDS</text>

      <!-- Nodes -->
      <!-- 1. Entry Modes -->
      <rect x="48" y="124" width="200" height="96" rx="6" fill="#ffffff" stroke="#64748b" stroke-width="1" stroke-dasharray="4,3"/>
      <rect x="60" y="132" width="48" height="16" rx="2" fill="#f8fafc" stroke="#94a3b8" stroke-width="0.8"/>
      <text x="84" y="143" fill="#475569" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">IO</text>
      <text x="148" y="174" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Entry Modes</text>
      <text x="148" y="196" fill="#475569" font-size="11.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">TUI · text · json · rpc</text>

      <!-- 2. Transcript Pairing -->
      <rect x="320" y="124" width="224" height="96" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.2"/>
      <rect x="332" y="132" width="56" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="360" y="143" fill="#075985" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PURE</text>
      <text x="432" y="174" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Transcript Pairing</text>
      <text x="432" y="196" fill="#075985" font-size="11.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Transcript.closePending</text>

      <!-- 3. Model Providers -->
      <rect x="616" y="124" width="220" height="96" rx="6" fill="#ffffff" stroke="#64748b" stroke-width="1" stroke-dasharray="4,3"/>
      <rect x="628" y="132" width="60" height="16" rx="2" fill="#f8fafc" stroke="#94a3b8" stroke-width="0.8"/>
      <text x="658" y="143" fill="#475569" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">IO + C</text>
      <text x="726" y="174" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Model Providers</text>
      <text x="726" y="196" fill="#475569" font-size="11.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">libcurl · Codex · Anthropic</text>

      <!-- 4. Run Lifecycle -->
      <rect x="48" y="304" width="200" height="104" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="60" y="312" width="64" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="92" y="323" fill="#075985" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">KERNEL</text>
      <text x="148" y="356" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Run Lifecycle</text>
      <text x="148" y="378" fill="#075985" font-size="11.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lifecycleStep .real</text>
      <text x="148" y="396" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">queues · abort · compact</text>

      <!-- 5. Session & Trust -->
      <rect x="320" y="304" width="224" height="104" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.2"/>
      <rect x="332" y="312" width="92" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="378" y="323" fill="#075985" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PURE + WITNESS</text>
      <text x="432" y="356" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Session &amp; Trust</text>
      <text x="432" y="378" fill="#075985" font-size="11.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Session · ProjectAccess</text>
      <text x="432" y="396" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PackageSource.parse</text>

      <!-- 6. Tools, Auth & Locks -->
      <rect x="616" y="304" width="220" height="104" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="628" y="312" width="96" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="676" y="323" fill="#075985" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">WITNESS + KERNEL</text>
      <text x="726" y="356" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Tools, Auth &amp; Locks</text>
      <text x="726" y="378" fill="#075985" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Permit · checkSplice · lockStep</text>
      <text x="726" y="396" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">read · write · edit · bash</text>

      <!-- 7. Shared ~/.pi/agent -->
      <rect x="920" y="124" width="216" height="112" rx="6" fill="#f8fafc" stroke="#334155" stroke-width="1"/>
      <rect x="932" y="132" width="48" height="16" rx="2" fill="#ffffff" stroke="#64748b" stroke-width="0.8"/>
      <text x="956" y="143" fill="#334155" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">DISK</text>
      <text x="1028" y="174" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">~/.pi/agent</text>
      <text x="1028" y="196" fill="#334155" font-size="11.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">auth · settings · trust</text>
      <text x="1028" y="214" fill="#475569" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">.jsonl sessions · packages</text>

      <!-- 8. Node.js Pi 1.5.2 -->
      <rect x="920" y="316" width="216" height="92" rx="6" fill="#ffffff" stroke="#64748b" stroke-width="1" stroke-dasharray="4,3"/>
      <rect x="932" y="324" width="68" height="16" rx="2" fill="#f8fafc" stroke="#94a3b8" stroke-width="0.8"/>
      <text x="966" y="335" fill="#475569" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">EXTERNAL</text>
      <text x="1028" y="366" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Node.js Pi 1.5.2</text>
      <text x="1028" y="388" fill="#475569" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">hand-modeled contender</text>

      <!-- Legend strip -->
      <line x1="24" y1="468" x2="1160" y2="468" stroke="#e2e8f0" stroke-width="1"/>
      <rect x="24" y="482" width="16" height="16" rx="3" fill="#eff6ff" stroke="#075985" stroke-width="1.2"/>
      <text x="48" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Pure code, witness, or step kernel (verified in Lean or Veil)</text>
      <rect x="404" y="482" width="16" height="16" rx="3" fill="#ffffff" stroke="#64748b" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="428" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Unverified IO shell, C shim, tool body, or external Node.js Pi</text>
      <rect x="816" y="482" width="16" height="16" rx="3" fill="#fffbeb" stroke="#d97706" stroke-width="1.2"/>
      <text x="840" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">AI-built WIP caution (DESIGN.md parity gaps)</text>
    </svg>
  </div>
</figure>
```

:::notes
Minute 1. LeanPi is an AI-built, work-in-progress Lean 4.35.0 port of the Pi 1.5.2 coding agent (`README.md`, `DESIGN.md`). A coding-agent harness runs the local tool loop around a stateless model API. LeanPi shares `~/.pi/agent` (`auth.json`, `settings.json`, `trust.json`, `.jsonl` sessions, and packages) concurrently with Node.js Pi. LeanPi is written in Lean to get a more trustworthy harness by formally verifying its critical parts, because the compiled functions are the ones the theorems are about. Caution: TypeScript and JavaScript extensions do not run, and parts of Powerline, multi-account rotation, and RPC parity remain unfinished.
:::

# Proofs cover pure gates and kernels inside an unverified IO shell

```html
<figure class="lp-diagram">
  <div class="lp-diagram-scroll">
    <svg viewBox="0 0 1184 516" role="img" aria-labelledby="s2-layers-title s2-layers-desc" xmlns="http://www.w3.org/2000/svg">
      <title id="s2-layers-title">Proved, finite-checked, and assumed boundaries on main</title>
      <desc id="s2-layers-desc">Unverified IO shell wrapping pure functions, private-constructor witnesses, and step kernels in Lean, paired with Veil explicit-state and temporal checks that call the production step kernels directly.</desc>
      <defs>
        <marker id="s2-arrow" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#475569"/>
        </marker>
        <marker id="s2-arrow-blue" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#075985"/>
        </marker>
        <marker id="s2-arrow-green" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#166534"/>
        </marker>
      </defs>

      <rect width="1184" height="516" rx="6" fill="#ffffff"/>

      <!-- Outer IO Shell (Assumed / Unverified) -->
      <rect x="24" y="20" width="736" height="432" rx="8" fill="#f8fafc" stroke="#64748b" stroke-width="1.3" stroke-dasharray="6,4"/>
      <rect x="44" y="12" width="356" height="16" rx="2" fill="#ffffff"/>
      <text x="222" y="24" fill="#475569" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.08em">UNVERIFIED IO SHELL &amp; ASSUMED ENVIRONMENT</text>

      <!-- IO Callers banner inside shell -->
      <rect x="48" y="40" width="688" height="60" rx="6" fill="#ffffff" stroke="#94a3b8" stroke-width="1" stroke-dasharray="4,3"/>
      <rect x="60" y="48" width="68" height="16" rx="2" fill="#f8fafc" stroke="#94a3b8" stroke-width="0.8"/>
      <text x="94" y="59" fill="#475569" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">ASSUMED</text>
      <text x="426" y="64" fill="#0f172a" font-size="14" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Runtime IO Callers (Agent · Rpc · RpcSession · Auth · Settings)</text>
      <text x="426" y="85" fill="#475569" font-size="10.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">35 cksum-pinned spans · Std.Mutex · 33 @[extern] decls · OS mkdir/rename</text>

      <!-- Connectors from IO callers into pure core -->
      <line x1="156" y1="100" x2="156" y2="148" stroke="#075985" stroke-width="1.2" marker-end="url(#s2-arrow-blue)"/>
      <rect x="164" y="116" width="48" height="16" rx="2" fill="#f8fafc"/>
      <text x="188" y="128" fill="#075985" font-size="9.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">CALLS</text>

      <line x1="392" y1="100" x2="392" y2="148" stroke="#075985" stroke-width="1.2" marker-end="url(#s2-arrow-blue)"/>
      <rect x="400" y="116" width="68" height="16" rx="2" fill="#f8fafc"/>
      <text x="434" y="128" fill="#075985" font-size="9.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">REQUIRES</text>

      <line x1="628" y1="100" x2="628" y2="148" stroke="#075985" stroke-width="1.2" marker-end="url(#s2-arrow-blue)"/>
      <rect x="636" y="116" width="84" height="16" rx="2" fill="#f8fafc"/>
      <text x="678" y="128" fill="#075985" font-size="9.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">EVENT/EFF</text>

      <!-- Build-time audit connectors -->
      <line x1="392" y1="356" x2="392" y2="308" stroke="#475569" stroke-width="1.1" stroke-dasharray="4,3" marker-end="url(#s2-arrow)"/>
      <rect x="400" y="324" width="60" height="16" rx="2" fill="#f8fafc"/>
      <text x="430" y="336" fill="#475569" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">POLICES</text>

      <line x1="628" y1="356" x2="628" y2="308" stroke="#475569" stroke-width="1.1" stroke-dasharray="4,3" marker-end="url(#s2-arrow)"/>
      <rect x="636" y="324" width="44" height="16" rx="2" fill="#f8fafc"/>
      <text x="658" y="336" fill="#475569" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PINS</text>

      <!-- Connectors from Step Kernels to Right-Column Veil Models -->
      <path d="M 736,204 H 780 Q 788,204 788,196 V 132 Q 788,124 796,124 H 820" fill="none" stroke="#166534" stroke-width="1.3" marker-end="url(#s2-arrow-green)"/>
      <rect x="764" y="100" width="52" height="16" rx="2" fill="#ffffff"/>
      <text x="790" y="112" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">STEPS</text>

      <path d="M 736,268 H 780 Q 788,268 788,276 V 340 Q 788,348 796,348 H 820" fill="none" stroke="#166534" stroke-width="1.3" marker-end="url(#s2-arrow-green)"/>
      <rect x="764" y="356" width="52" height="16" rx="2" fill="#ffffff"/>
      <text x="790" y="368" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">STEPS</text>

      <!-- Inner Core: 3 Blue Solid Cards -->
      <!-- Card 1: Pure Functions -->
      <rect x="48" y="148" width="216" height="160" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="60" y="158" width="96" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="108" y="169" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PROVED · PURE</text>
      <text x="156" y="200" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Pure Functions</text>
      <text x="156" y="226" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">closePending (T1, T2)</text>
      <text x="156" y="248" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Session (T3, T4, R5)</text>
      <text x="156" y="270" fill="#075985" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PackageSource.parse_safe</text>
      <text x="156" y="292" fill="#334155" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Under stated hypotheses</text>

      <!-- Card 2: Private Witnesses -->
      <rect x="284" y="148" width="216" height="160" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="296" y="158" width="112" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="352" y="169" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PROVED · WITNESS</text>
      <text x="392" y="200" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Private Witnesses</text>
      <text x="392" y="226" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Guard.Permit</text>
      <text x="392" y="248" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Settings.ProjectAccess</text>
      <text x="392" y="270" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Auth.CheckedSplice</text>
      <text x="392" y="292" fill="#334155" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Minted only after check</text>

      <!-- Card 3: Pure Step Kernels -->
      <rect x="520" y="148" width="216" height="160" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="532" y="158" width="112" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="588" y="169" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">AUDITED · KERNEL</text>
      <text x="628" y="200" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Step Kernels</text>
      <text x="628" y="226" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lifecycleStep .real</text>
      <text x="628" y="244" fill="#334155" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">L1-L5, L7, L8, R7, R8</text>
      <text x="628" y="268" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lockStep .real</text>
      <text x="628" y="286" fill="#334155" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K8 gates · K9-K11 any-N</text>

      <!-- Build-time audit bar -->
      <rect x="48" y="356" width="688" height="76" rx="6" fill="#ffffff" stroke="#0f172a" stroke-width="1.2"/>
      <rect x="60" y="364" width="92" height="16" rx="2" fill="#f8fafc" stroke="#475569" stroke-width="0.8"/>
      <text x="106" y="375" fill="#0f172a" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">BUILD GATES</text>
      <text x="392" y="398" fill="#0f172a" font-size="14" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">LeanPi.Audit.run · PROOF.LeanPiProofs.Code.Verified · scripts/fv-check.sh</text>
      <text x="392" y="418" fill="#334155" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">6 private ctors · 0 unsafe/implemented_by · 3 standard axioms · 32 ledger rows · 25 D-pins</text>

      <!-- Right Column Top: Veil RPC Concurrency Model -->
      <rect x="820" y="20" width="340" height="204" rx="6" fill="#f0fdf4" stroke="#166534" stroke-width="1.4"/>
      <rect x="832" y="30" width="148" height="16" rx="2" fill="#ffffff" stroke="#166534" stroke-width="0.8"/>
      <text x="906" y="41" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">FINITE-CHECKED · RPC</text>
      <text x="990" y="70" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Veil RPC Lifecycle</text>
      <text x="990" y="96" fill="#166534" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle"><title>SPEC.LeanPiSpec.Definitions.Models.Lifecycle</title>Lifecycle.lean (42 actions)</text>
      <text x="990" y="118" fill="#166534" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">#model_check: 10,461,506 states</text>
      <text x="990" y="140" fill="#166534" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">#temporal_check: 60k &amp; 88k (L9)</text>
      <line x1="844" y1="158" x2="1136" y2="158" stroke="#bbf7d0" stroke-width="1"/>
      <text x="990" y="180" fill="#14532d" font-size="11" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">TLA+-style transitions inside Lean:</text>
      <text x="990" y="200" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">calls lifecycleStep .real directly (D1)</text>

      <!-- Right Column Bottom: Veil Lock Concurrency Models -->
      <rect x="820" y="248" width="340" height="204" rx="6" fill="#f0fdf4" stroke="#166534" stroke-width="1.4"/>
      <rect x="832" y="258" width="196" height="16" rx="2" fill="#ffffff" stroke="#166534" stroke-width="0.8"/>
      <text x="930" y="269" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">VEIL · LOCKS (FINITE &amp; ANY-N)</text>
      <text x="990" y="298" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Veil Shared-File Locks</text>
      <text x="990" y="324" fill="#166534" font-size="10.4" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">ConfigLock/Ten: 122..28k · TLC 31/31</text>
      <text x="990" y="346" fill="#166534" font-size="10.4" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">AuthLock &amp; Threshold (K1): 100k..7.18M</text>
      <text x="990" y="368" fill="#075985" font-size="10.4" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Any-N (K9-K10): ConfigLockAll, AuthLockAll</text>
      <line x1="844" y1="386" x2="1136" y2="386" stroke="#bbf7d0" stroke-width="1"/>
      <text x="990" y="408" fill="#14532d" font-size="11" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">SMT #check_invariants (trust false):</text>
      <text x="990" y="428" fill="#334155" font-size="10.4" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">refinement to lockStep vs JS Pi 1.5.2</text>

      <!-- Legend strip -->
      <line x1="24" y1="468" x2="1160" y2="468" stroke="#e2e8f0" stroke-width="1"/>
      <rect x="24" y="482" width="16" height="16" rx="3" fill="#eff6ff" stroke="#075985" stroke-width="1.3"/>
      <text x="48" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Proved or constructor-audited in Lean (Verified.lean, Audit.run)</text>
      <rect x="424" y="482" width="16" height="16" rx="3" fill="#f0fdf4" stroke="#166534" stroke-width="1.3"/>
      <text x="448" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Veil finite checks &amp; SMT-proved invariants (#check_invariants)</text>
      <rect x="856" y="482" width="16" height="16" rx="3" fill="#f8fafc" stroke="#64748b" stroke-width="1.2" stroke-dasharray="4,3"/>
      <text x="880" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Assumed (IO shell, OS, JS Pi model)</text>
    </svg>
  </div>
</figure>
```

:::notes
Minute 2. Verification attaches to three shapes inside the `IO` binary: pure functions (`Transcript.closePending`, `Session`, `PackageSource.parse`), private-constructor witnesses (`Permit`, `ProjectAccess`, `CheckedSplice`), and two pure step kernels (`lifecycleStep .real` and `lockStep .real`, with six lock-gate theorems in `LockTheorems.lean` for `K8`). Lean has indirect ways around `private mk`, so `LeanPi.Audit.run` inspects elaborated terms across `LeanPi.*` and `Main` at build time. `SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean` pins `#print axioms`, and `scripts/fv-check.sh` checks all 32 ledger rows, their mutant guards, 35 checksum-pinned source spans, and 25 stage-D pins. Veil (`verse-lab/veil`) handles concurrency inside Lean: `#model_check interpreted` and `#temporal_check` check finite schedules, and `#check_invariants` with `veil.smt.trust false` proves multi-process lock invariants (`ConfigLockAll` and `AuthLockAll`), which `K9` and `K10` carry to `lockStep .real` by refinement; `K11` proves conditional freshness directly in Lean. `tla/ConfigLock.tla` and `scripts/tlc-check.sh` cross-check the 31 settings and trust runs in TLC.
:::

# Worked example: `real_settled_once` and two RPC races Veil caught

:::::attr («data-bp-pair» := "lifecycle")
:::vstack
Let {name}`Lifecycle.ack` map {name Lifecycle.Effect.started}`.started` to `some true`, {name Lifecycle.Effect.settled}`.settled` to `some false`, and other effects to `none`.

From any state with `s.owed = 0` on any event sequence without {name Lifecycle.Event.abandon}`.abandon`, {name}`Lifecycle.real_settled_once` proves that starts and settlements alternate ({name}`Lifecycle.Alternates` `s.busy`). This closes race `R2`.
:::
:::::

```html
<figure class="lp-diagram">
  <div class="lp-diagram-scroll">
    <svg viewBox="0 0 1184 164" role="img" aria-labelledby="s3-races-title s3-races-desc" xmlns="http://www.w3.org/2000/svg">
      <title id="s3-races-title">Veil RPC schedule model and discovered races</title>
      <desc id="s3-races-desc">SPEC.LeanPiSpec.Definitions.Models.Lifecycle wraps lifecycleStep across 42 thread actions over 10.46M safety states and 60,318 and 87,993 product states. It found races R7 and R8, while L6 and R3 stay failing for Pi parity.</desc>
      <defs>
        <marker id="s3-arrow" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#166534"/>
        </marker>
      </defs>

      <rect width="1184" height="164" rx="6" fill="#ffffff"/>

      <!-- Connectors -->
      <line x1="308" y1="82" x2="356" y2="82" stroke="#166534" stroke-width="1.3" marker-end="url(#s3-arrow)"/>
      <rect x="312" y="58" width="40" height="16" rx="2" fill="#ffffff"/>
      <text x="332" y="70" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">FOUND</text>

      <line x1="644" y1="82" x2="684" y2="82" stroke="#166534" stroke-width="1.3" marker-end="url(#s3-arrow)"/>
      <rect x="652" y="58" width="24" height="16" rx="2" fill="#ffffff"/>
      <text x="664" y="70" fill="#166534" font-size="10" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">&amp;</text>

      <!-- Node 1: Veil RPC Model -->
      <rect x="20" y="18" width="288" height="128" rx="6" fill="#f0fdf4" stroke="#166534" stroke-width="1.4"/>
      <rect x="32" y="28" width="128" height="16" rx="2" fill="#ffffff" stroke="#166534" stroke-width="0.8"/>
      <text x="96" y="39" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">VEIL RPC MODEL</text>
      <text x="164" y="68" fill="#0f172a" font-size="14" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle"><title>SPEC.LeanPiSpec.Definitions.Models.Lifecycle</title>Lifecycle.lean</text>
      <text x="164" y="92" fill="#166534" font-size="10.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">42 actions around lifecycleStep</text>
      <text x="164" y="112" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">10,461,506 safety states (6 flags)</text>
      <text x="164" y="130" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">60,318 &amp; 87,993 product states (L9)</text>

      <!-- Node 2: Race R7 -->
      <rect x="356" y="18" width="288" height="128" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.3"/>
      <rect x="368" y="28" width="124" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="430" y="39" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">CAUGHT BY VEIL · R7</text>
      <text x="500" y="68" fill="#0f172a" font-size="14" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">clear_queue Before Drain</text>
      <text x="500" y="92" fill="#334155" font-size="10.8" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Emptied queue between continue &amp; drain</text>
      <text x="500" y="112" fill="#075985" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Fix: claim batch inside .settle</text>
      <text x="500" y="130" fill="#475569" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">real_continue_delivers · 326 states</text>

      <!-- Node 3: Race R8 -->
      <rect x="684" y="18" width="288" height="128" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.3"/>
      <rect x="696" y="28" width="124" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="758" y="39" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">CAUGHT BY VEIL · R8</text>
      <text x="828" y="68" fill="#0f172a" font-size="14" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Stale Compact Cleanup</text>
      <text x="828" y="92" fill="#334155" font-size="10.8" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Late outer finally cleared newer compact</text>
      <text x="828" y="112" fill="#075985" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Fix: monotonic compactGen check</text>
      <text x="828" y="130" fill="#475569" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">real_compactEnd_own · 3,919 states</text>

      <!-- Node 4: Pinned Parity Failure L6/R3 -->
      <rect x="996" y="18" width="168" height="128" rx="6" fill="#fef2f2" stroke="#b91c1c" stroke-width="1.3"/>
      <rect x="1008" y="28" width="96" height="16" rx="2" fill="#ffffff" stroke="#b91c1c" stroke-width="0.8"/>
      <text x="1056" y="39" fill="#991b1b" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PINNED FAIL</text>
      <text x="1080" y="68" fill="#7f1d1d" font-size="14" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">L6 / R3</text>
      <text x="1080" y="92" fill="#991b1b" font-size="10.8" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Throw leaves queue</text>
      <text x="1080" y="112" fill="#991b1b" font-size="10.5" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">for next prompt</text>
      <text x="1080" y="130" fill="#7f1d1d" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Kept for Pi parity</text>
    </svg>
  </div>
</figure>
```

:::notes
Minute 3. `SRC/LEAN/PROOF/LeanPiProofs/Code/LifecycleTheorems.lean` proves unbounded-trace theorems on `lifecycleStep .real`: single-flight admission (`L1`), prompt and compaction exclusion (`L2`), abort stopping runs (`L3`, `L4`), queue conservation up to handoff (`L5`), start and settlement alternation (`L7`, shown above), and release of held bash records for writing before settlement, except after a failed append (`L8`). Applying `real_settled_once` to RPC assumes `Std.Mutex` exclusion, `started` and `agent_settled` emitted inside `Queues.applyWith`, ordered stdout, and no `.abandon` write failure. Around that kernel, `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean` models the RPC reader, worker, compaction, bash counter, `lifecycle` mutex, and three lock-free flags across 42 actions. `#model_check interpreted` explores `10,461,506` states (63-bit fingerprint collision bound below `6.0 * 10^-6`, `D13`), and `#temporal_check` checks `settles` (`L9`) on `60,318` and `87,993` product states under `D14` fairness. Races `R1`, `R2`, and `R4` were confirmed and fixed (`7,354`, `42`, and `50` states), `R5` and `R6` were refuted, `R7` and `R8` were found by Veil and fixed, and `L6` and `R3` (`steeringAcrossRuns`) stay failing for Pi 1.5.2 parity.
:::

# Shared locks hold under stall bounds and fail next to Pi's refresher

```html
<figure class="lp-diagram">
  <div class="lp-diagram-scroll">
    <svg viewBox="0 0 1184 516" role="img" aria-labelledby="s4-locks-title s4-locks-desc" xmlns="http://www.w3.org/2000/svg">
      <title id="s4-locks-title">Shared ~/.pi/agent lock kernel, finite checks, and any-N theorems (K1-K11)</title>
      <desc id="s4-locks-desc">Lock.lockStep .real has six gate theorems (K8) and steps LeanPi inside finite Veil models (K1-K7, ConfigLockTen with TLC 31/31 cross-check) and any-number-of-processes proofs (K9-K11) against Node.js Pi 1.5.2.</desc>
      <defs>
        <marker id="s4-arrow-green" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#166534"/>
        </marker>
        <marker id="s4-arrow-red" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#b91c1c"/>
        </marker>
      </defs>

      <rect width="1184" height="516" rx="6" fill="#ffffff"/>

      <!-- Connectors (drawn before boxes, orthogonal, 8px label gap) -->
      <line x1="280" y1="96" x2="344" y2="96" stroke="#166534" stroke-width="1.3" marker-end="url(#s4-arrow-green)"/>
      <rect x="286" y="72" width="52" height="16" rx="2" fill="#ffffff"/>
      <text x="312" y="84" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">CONFIG</text>

      <line x1="280" y1="244" x2="344" y2="244" stroke="#166534" stroke-width="1.3" marker-end="url(#s4-arrow-green)"/>
      <rect x="290" y="220" width="44" height="16" rx="2" fill="#ffffff"/>
      <text x="312" y="232" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">AUTH</text>

      <line x1="744" y1="96" x2="796" y2="96" stroke="#b91c1c" stroke-width="1.3" marker-end="url(#s4-arrow-red)"/>
      <rect x="748" y="72" width="44" height="16" rx="2" fill="#ffffff"/>
      <text x="770" y="84" fill="#b91c1c" font-size="8.8" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K3/K6</text>

      <line x1="744" y1="244" x2="796" y2="244" stroke="#b91c1c" stroke-width="1.3" marker-end="url(#s4-arrow-red)"/>
      <rect x="748" y="220" width="44" height="16" rx="2" fill="#ffffff"/>
      <text x="770" y="232" fill="#b91c1c" font-size="8.8" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K1/K11</text>

      <!-- Left Anchor: lockStep .real -->
      <rect x="24" y="20" width="256" height="304" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="36" y="30" width="144" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="108" y="41" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PURE LOCK KERNEL · K8</text>
      <text x="152" y="72" fill="#0f172a" font-size="15.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Lock.lockStep .real</text>
      <text x="152" y="92" fill="#334155" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">LockClient (18 phases · private mk)</text>
      <text x="152" y="110" fill="#075985" font-size="10" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K8: 6 gate theorems over every run</text>
      <line x1="44" y1="124" x2="260" y2="124" stroke="#bfdbfe" stroke-width="1"/>
      <text x="152" y="146" fill="#075985" font-size="11" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">LockConfig.config</text>
      <text x="152" y="164" fill="#334155" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">10 s stale · 10 attempts · no renew</text>
      <text x="152" y="192" fill="#075985" font-size="11" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">LockConfig.auth</text>
      <text x="152" y="210" fill="#334155" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">30 s stale · 2 s renew · pre-commit</text>
      <line x1="44" y1="226" x2="260" y2="226" stroke="#bfdbfe" stroke-width="1"/>
      <text x="152" y="250" fill="#0f172a" font-size="12" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">4 LockVariant Mutants</text>
      <text x="152" y="272" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">ignoreHeldLock · skipOwnershipCheck</text>
      <text x="152" y="290" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">noRenewBeforeCommit · noTouch</text>

      <!-- Top-Middle: ConfigLock & K9 -->
      <rect x="344" y="20" width="400" height="140" rx="6" fill="#f0fdf4" stroke="#166534" stroke-width="1.4"/>
      <rect x="356" y="30" width="224" height="16" rx="2" fill="#ffffff" stroke="#166534" stroke-width="0.8"/>
      <text x="468" y="41" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">CONFIG &amp; TRUST · K2, K4, K5, K7, K9</text>
      <text x="544" y="66" fill="#0f172a" font-size="14" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">ConfigLock, Ten &amp; ConfigLockAll/Kernel</text>
      <text x="544" y="88" fill="#166534" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K2/K4/K5: 122 · K7 (&lt;=10t): 7,287 · Ten: 28,047</text>
      <text x="544" y="108" fill="#075985" font-size="10.2" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K9 (any N, any tries): MaxPause + MaxGap &lt;= 10</text>
      <text x="544" y="128" fill="#166534" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">TLC cross-check (tla/ConfigLock.tla): 31/31 agree</text>
      <text x="544" y="148" fill="#991b1b" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Fails at 11 ticks (hold or stat window takeover)</text>

      <!-- Top-Right: Absent settings.json Failure (K3, K6) -->
      <rect x="796" y="20" width="364" height="140" rx="6" fill="#fef2f2" stroke="#b91c1c" stroke-width="1.4"/>
      <rect x="808" y="30" width="144" height="16" rx="2" fill="#ffffff" stroke="#b91c1c" stroke-width="0.8"/>
      <text x="880" y="41" fill="#991b1b" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PINNED FAILURE · K3, K6</text>
      <text x="978" y="68" fill="#7f1d1d" font-size="14.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Absent settings.json (0 Stall)</text>
      <text x="978" y="92" fill="#991b1b" font-size="10.5" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Pi computes first write before locking (D23)</text>
      <text x="978" y="112" fill="#334155" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">LeanPi locks &amp; writes; Pi then overwrites</text>
      <text x="978" y="134" fill="#166534" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Variant piLockFirst passes: 122 states</text>

      <!-- Middle-Middle: AuthLock & K10 Without Pi's Refresher -->
      <rect x="344" y="180" width="400" height="144" rx="6" fill="#f0fdf4" stroke="#166534" stroke-width="1.4"/>
      <rect x="356" y="190" width="224" height="16" rx="2" fill="#ffffff" stroke="#166534" stroke-width="0.8"/>
      <text x="468" y="201" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">AUTH LOCK · K1, K10 (NO PI REFRESHER)</text>
      <text x="544" y="226" fill="#0f172a" font-size="14" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">AuthLock, Threshold &amp; AuthLockAll/Refines</text>
      <text x="544" y="248" fill="#166534" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K1 finite: 0t (100k) · &lt;=8t (5.49M) · 9t fail</text>
      <text x="544" y="268" fill="#075985" font-size="10.2" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K10 (any N, empty lock): MaxPause + MaxGap &lt;= 8</text>
      <text x="544" y="288" fill="#166534" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">1,023 VCs (7 by hand) -&gt; safe_production</text>
      <text x="544" y="308" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">9t hold &amp; 11t stat window replays fail</text>

      <!-- Middle-Right: AuthLock Run 3 & K11 Next to Pi's Refresher -->
      <rect x="796" y="180" width="364" height="144" rx="6" fill="#fef2f2" stroke="#b91c1c" stroke-width="1.4"/>
      <rect x="808" y="190" width="188" height="16" rx="2" fill="#ffffff" stroke="#b91c1c" stroke-width="0.8"/>
      <text x="902" y="201" fill="#991b1b" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PINNED FAILURE · K1 RUN 3 &amp; K11</text>
      <text x="978" y="226" fill="#7f1d1d" font-size="14.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Next to Pi's Refresher (0 Stall)</text>
      <text x="978" y="248" fill="#166534" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K1 Run 3 (1+1): freshness holds (774,782)</text>
      <text x="978" y="268" fill="#991b1b" font-size="10.2" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K11 (3 refreshers + starting Pi): fails (D39)</text>
      <text x="978" y="288" fill="#991b1b" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Pi unchecked rmdir removes LeanPi's lock</text>
      <text x="978" y="308" fill="#075985" font-size="10" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Theorem: fresh_of_conditions_production</text>

      <!-- Bottom: Model Assumptions & Scope -->
      <rect x="24" y="344" width="1136" height="104" rx="6" fill="#f8fafc" stroke="#64748b" stroke-width="1.1" stroke-dasharray="5,4"/>
      <rect x="36" y="354" width="264" height="16" rx="2" fill="#ffffff" stroke="#94a3b8" stroke-width="0.8"/>
      <text x="168" y="365" fill="#475569" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">TRUSTED SHELL &amp; SCOPE (D13, D25-D30, D38-D41)</text>
      <text x="592" y="390" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Hand-Modeled IO Shells &amp; Node.js Pi 1.5.2 (proper-lockfile 4.1.2)</text>
      <text x="592" y="412" fill="#334155" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Per-hold MaxPause &amp; stat-window MaxGap (D30) · K10 data &amp; cold-adapter assumptions (D38)</text>
      <text x="592" y="432" fill="#475569" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Atomic Write (D28) · uniform 63-bit hash: P(collision) &lt; 3e-6 per run (D13) · TLC 31/31 cross-check outside fv-check (D40)</text>

      <!-- Legend strip -->
      <line x1="24" y1="468" x2="1160" y2="468" stroke="#e2e8f0" stroke-width="1"/>
      <rect x="24" y="482" width="16" height="16" rx="3" fill="#eff6ff" stroke="#075985" stroke-width="1.3"/>
      <text x="48" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Pure lock kernel &amp; Lean proofs (K8-K11)</text>
      <rect x="304" y="482" width="16" height="16" rx="3" fill="#f0fdf4" stroke="#166534" stroke-width="1.3"/>
      <text x="328" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Passing Veil &amp; SMT bounds (K1, K2, K4, K5, K7, K9, K10)</text>
      <rect x="692" y="482" width="16" height="16" rx="3" fill="#fef2f2" stroke="#b91c1c" stroke-width="1.3"/>
      <text x="716" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Pinned 0-stall failure (K3/K6; K1/K11)</text>
      <rect x="1032" y="482" width="16" height="16" rx="3" fill="#f8fafc" stroke="#64748b" stroke-width="1.1" stroke-dasharray="4,3"/>
      <text x="1056" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Assumed</text>
    </svg>
  </div>
</figure>
```

:::notes
Minute 4. Both programs guard `auth.json`, `settings.json`, and `trust.json` with `<file>.lock` directories (`SRC/LEAN/CODE/LeanPi/Lock.lean`). One pure kernel, `lockStep .real`, drives both `Settings.withConfigLock` (`10 s` stale, ten attempts, no renew) and `Auth.withLock` (`30 s` stale, `2 s` renew during HTTP polls and before `rename`). Row `K8` proves six gate theorems over every run of `lockStep .real` (`SRC/LEAN/PROOF/LeanPiProofs/Code/LockTheorems.lean`). For `settings.json` and `trust.json`, finite runs (`ConfigLock`, `K2`, `K4`, `K5`, `K7`) pass at zero stall (`122` states) and through `10` ticks (`7,287` states; `28,047` at ten attempts in `ConfigLockTen`, `D41`), and TLC agrees across all 31 runs (`tla/ConfigLock.tla`, `D40`). Row `K9` (`ConfigLockAll` and `ConfigLockKernel`) proves those properties for any finite number of writers and any attempt limit under `MaxPause + MaxGap <= 10` (per hold and per stat window, `D30`), while absent `settings.json` still fails at zero stall (`K3`, `K6`, `D23`). For `auth.json`, `K1` finite runs pass without Pi's refresher through `8` ticks (`5,487,352` states), and `K10` (`AuthLockAll` and `AuthLockRefines`) proves safety for any finite number of processes without Pi's refresher under `MaxPause + MaxGap <= 8` (`D38`). Next to Pi's refresher (`K1` Run 3 and `K11`, `D39`), Pi's unchecked release removes LeanPi's lock after a starting Pi steals Pi's refresher lock at `11 s`; with three refreshers and a starting Pi (`K11`), LeanPi's ownership and freshness both fail at zero stall, while `fresh_of_conditions_production` states the three conditions under which freshness holds.
:::

# Coverage map and four commands to check every proof and model

```html
<figure class="lp-diagram">
  <div class="lp-diagram-scroll">
    <svg viewBox="0 0 1184 516" role="img" aria-labelledby="s5-map-title s5-map-desc" xmlns="http://www.w3.org/2000/svg">
      <title id="s5-map-title">Verification coverage map and reproduction commands on main</title>
      <desc id="s5-map-desc">Three-column map separating Lean-proved and Veil-checked boundaries from trusted assumptions and unverified runtime modules, followed by four commands to reproduce all formal checks on main.</desc>
      <defs>
        <marker id="s5-arrow" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#075985"/>
        </marker>
      </defs>

      <rect width="1184" height="516" rx="6" fill="#ffffff"/>

      <!-- Column 1: Covered -->
      <rect x="24" y="20" width="360" height="292" rx="8" fill="rgba(7,89,133,0.03)" stroke="#075985" stroke-width="1.3"/>
      <rect x="44" y="12" width="224" height="16" rx="2" fill="#ffffff"/>
      <text x="156" y="24" fill="#075985" font-size="10" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.08em">COVERED (PROOFS &amp; MODELS)</text>

      <rect x="44" y="42" width="320" height="74" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.1"/>
      <text x="204" y="66" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Local Gates &amp; History (Lean)</text>
      <text x="204" y="88" fill="#075985" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Permit · ProjectAccess · PackageSource</text>
      <text x="204" y="104" fill="#334155" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">CheckedSplice · closePending · Session</text>

      <rect x="44" y="128" width="320" height="74" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.1"/>
      <text x="204" y="152" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Step Kernels &amp; Trace Proofs (Lean)</text>
      <text x="204" y="174" fill="#075985" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lifecycleStep (L1-L5, L7, L8, R7, R8)</text>
      <text x="204" y="190" fill="#334155" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lockStep (K8 gates; K9-K11 any-N)</text>

      <rect x="44" y="214" width="320" height="80" rx="6" fill="#f0fdf4" stroke="#166534" stroke-width="1.1"/>
      <text x="204" y="238" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Bounded Schedules &amp; TLC (Veil)</text>
      <text x="204" y="260" fill="#166534" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">RPC: 10.46M safety · 60k &amp; 88k settles (L9)</text>
      <text x="204" y="278" fill="#166534" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Locks (K1-K7, Ten): 122..7.18M · TLC 31/31</text>

      <!-- Column 2: Trusted & Assumed -->
      <rect x="412" y="20" width="360" height="292" rx="8" fill="#f8fafc" stroke="#64748b" stroke-width="1.2" stroke-dasharray="5,4"/>
      <rect x="432" y="12" width="232" height="16" rx="2" fill="#ffffff"/>
      <text x="548" y="24" fill="#475569" font-size="10" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.08em">TRUSTED BASE &amp; ASSUMED</text>

      <rect x="432" y="42" width="320" height="74" rx="6" fill="#ffffff" stroke="#94a3b8" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="592" y="66" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Proof &amp; Model Checkers</text>
      <text x="592" y="88" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Lean 4.35 kernel + 3 standard axioms</text>
      <text x="592" y="104" fill="#475569" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Veil checkers · SMT trust false (9 hand VCs)</text>

      <rect x="432" y="128" width="320" height="74" rx="6" fill="#ffffff" stroke="#94a3b8" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="592" y="152" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Hand-Modeled Glue &amp; External Pi</text>
      <text x="592" y="174" fill="#334155" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">35 CITED_SPANS · 25 STAGE_D_PINS (not proved)</text>
      <text x="592" y="190" fill="#475569" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">JS Pi 1.5.2 &amp; proper-lockfile 4.1.2</text>

      <rect x="432" y="214" width="320" height="80" rx="6" fill="#ffffff" stroke="#94a3b8" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="592" y="238" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">OS, Clock &amp; Fingerprint Bounds</text>
      <text x="592" y="260" fill="#334155" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Atomic mkdir/rename · MaxPause + MaxGap (D30)</text>
      <text x="592" y="278" fill="#475569" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K10 (D38) · D14 · uniform hash: P(coll) &lt; 6e-6</text>

      <!-- Column 3: Not Covered -->
      <rect x="800" y="20" width="360" height="292" rx="8" fill="#fffbeb" stroke="#d97706" stroke-width="1.2" stroke-dasharray="5,4"/>
      <rect x="820" y="12" width="268" height="16" rx="2" fill="#ffffff"/>
      <text x="954" y="24" fill="#92400e" font-size="10" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.08em">NOT COVERED (TESTS &amp; REVIEW)</text>

      <rect x="820" y="42" width="320" height="74" rx="6" fill="#ffffff" stroke="#f59e0b" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="980" y="66" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Network, C Shims &amp; Terminal UI</text>
      <text x="980" y="88" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">HTTP/SSE providers · 33 @[extern] decls</text>
      <text x="980" y="104" fill="#475569" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">TUI · Powerline · OAuth server</text>

      <rect x="820" y="128" width="320" height="74" rx="6" fill="#ffffff" stroke="#f59e0b" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="980" y="152" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Tool Bodies &amp; Trust Carve-Outs</text>
      <text x="980" y="174" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">read/write/edit/bash after Permit</text>
      <text x="980" y="190" fill="#475569" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">RPC user bash · sessionDir · AGENTS.md</text>

      <rect x="820" y="214" width="320" height="80" rx="6" fill="#ffffff" stroke="#f59e0b" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="980" y="238" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Filesystem Edge Cases</text>
      <text x="980" y="260" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Pre-lock auth {} · disk symlinks</text>
      <text x="980" y="278" fill="#475569" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">ftruncate writes · multi-proc sessions</text>

      <!-- Bottom Reproduction Pipeline (4 commands on main) -->
      <rect x="24" y="336" width="1136" height="116" rx="8" fill="#f8fafc" stroke="#0f172a" stroke-width="1.2"/>
      <rect x="44" y="328" width="464" height="16" rx="2" fill="#ffffff"/>
      <text x="276" y="340" fill="#0f172a" font-size="10" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.06em">CHECK IT YOURSELF FROM REPO ROOT (STAGE-D LINUX TIMINGS)</text>

      <!-- Pipeline Arrows (drawn before command boxes) -->
      <line x1="296" y1="391" x2="324" y2="391" stroke="#075985" stroke-width="1.2" marker-end="url(#s5-arrow)"/>
      <line x1="576" y1="391" x2="604" y2="391" stroke="#075985" stroke-width="1.2" marker-end="url(#s5-arrow)"/>
      <line x1="856" y1="391" x2="884" y2="391" stroke="#075985" stroke-width="1.2" marker-end="url(#s5-arrow)"/>

      <rect x="44" y="356" width="252" height="70" rx="6" fill="#ffffff" stroke="#075985" stroke-width="1.1"/>
      <text x="170" y="378" fill="#075985" font-size="11.5" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lake build LeanPiVerification</text>
      <text x="170" y="396" fill="#334155" font-size="10.2" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Audit.run + Verified.lean</text>
      <text x="170" y="414" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">23 s clean</text>

      <rect x="324" y="356" width="252" height="70" rx="6" fill="#ffffff" stroke="#075985" stroke-width="1.1"/>
      <text x="450" y="378" fill="#075985" font-size="11.5" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">sh scripts/fv-check.sh</text>
      <text x="450" y="396" fill="#334155" font-size="10.2" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">32 rows, 35 spans, 25 D-pins</text>
      <text x="450" y="414" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">3 s (after verification build)</text>

      <rect x="604" y="356" width="252" height="70" rx="6" fill="#ffffff" stroke="#166534" stroke-width="1.1"/>
      <text x="730" y="378" fill="#166534" font-size="11.5" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lake build LeanPiSpec LeanPiProofs</text>
      <text x="730" y="396" fill="#334155" font-size="10.2" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Lifecycle, ConfigLock*, AuthLock*</text>
      <text x="730" y="414" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">923 s clean (AuthLockAll 886 s)</text>

      <rect x="884" y="356" width="256" height="70" rx="6" fill="#ffffff" stroke="#166534" stroke-width="1.1"/>
      <text x="1012" y="378" fill="#166534" font-size="11" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lake build LeanPiSpecSlow</text>
      <text x="1012" y="396" fill="#334155" font-size="10.2" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">AuthLockThreshold (8/9/10 s)</text>
      <text x="1012" y="414" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">1,983 s clean</text>

      <text x="592" y="443" fill="#475569" font-size="9.4" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Clean checkout at 5cc4388 with Veil deps prebuilt · Optional TLC cross-check: sh scripts/tlc-check.sh (20 s, 31 runs, needs Java/TLC)</text>

      <!-- Legend strip -->
      <line x1="24" y1="468" x2="1160" y2="468" stroke="#e2e8f0" stroke-width="1"/>
      <rect x="24" y="482" width="16" height="16" rx="3" fill="#eff6ff" stroke="#075985" stroke-width="1.2"/>
      <text x="48" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Proved or audited in Lean</text>
      <rect x="220" y="482" width="16" height="16" rx="3" fill="#f0fdf4" stroke="#166534" stroke-width="1.2"/>
      <text x="244" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Finite Veil check &amp; TLC</text>
      <rect x="404" y="482" width="16" height="16" rx="3" fill="#f8fafc" stroke="#64748b" stroke-width="1.1" stroke-dasharray="4,3"/>
      <text x="428" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Trusted / assumed</text>
      <rect x="572" y="482" width="16" height="16" rx="3" fill="#fffbeb" stroke="#d97706" stroke-width="1.1" stroke-dasharray="4,3"/>
      <text x="596" y="489" fill="#334155" font-size="11.2" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Offline tests: LEANPI_LIVE=0 tests/run.sh</text>
      <text x="596" y="505" fill="#334155" font-size="11.2" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Oracle check: python3 -I tests/rpc.py --oracle</text>
    </svg>
  </div>
</figure>
```

:::notes
Minute 5. Everything outside the pure functions, witnesses, and two step kernels relies on code review and tests (`LEANPI_LIVE=0 tests/run.sh`, `python3 -I tests/rpc.py --oracle`): HTTP and SSE providers, `libcurl` and 33 pinned Lean `@[extern]` declarations, the terminal UI and Powerline, tool bodies after `Guard.Permit` and RPC's direct user `bash`, OAuth's callback server, startup `sessionDir` and `AGENTS.md` or `CLAUDE.md` outside `ProjectAccess`, pre-lock `{}` creation in `storeOAuth`, disk symlinks, `export_html` hard links, `ftruncate` partial writes, and multi-process session edits. The trusted base includes the Lean `4.35.0` kernel and compiler (`[propext, Classical.choice, Quot.sound]`), Veil's explicit-state and temporal checkers (`Smoke`, `ConfigLockAll`, and `AuthLockAll` enforce `veil.smt.trust false` with nine `Tick` goals proved by hand), `Std.Mutex`, and `Compat.Json.parse`. TLC cross-checks the 31 settings and trust runs via `scripts/tlc-check.sh` (outside `fv-check.sh`, not part of any formal claim). Timings shown are stage-D Linux aarch64 clean-clone wall times from `FV-LEDGER.md` (at `5cc4388`, Veil packages already built). Rebuild this deck in `docs/` with `lake build LeanPiSlides` and `lake env lean --run LeanPiSlidesMain.lean` (or `lake exe leanpi-slides` on macOS).
:::
