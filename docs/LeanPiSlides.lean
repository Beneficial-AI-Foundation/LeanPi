import VersoSlides
import LeanPi.AuditCanary
import LeanPi.Auth
import LeanPi.Guard
import LeanPi.Interactive
import LeanPi.Lifecycle
import LeanPi.LifecycleTheorems
import LeanPi.LifecycleTraces
import LeanPi.Lock
import LeanPi.LockTheorems
import LeanPi.PackageSource
import LeanPi.Session
import LeanPi.Settings
import LeanPi.Tools.Bash
import LeanPi.Transcript
import LeanPi.TranscriptTheorems
import LeanPi.Types

open VersoSlides
open LeanPi

namespace LeanPiSlidesData

structure ExcerptSpec where
  id : String
  kind : String
  title : String
  provenance : String
  metaLabel : String
  repoPath : String
  ranges : Array (Nat × Nat)
  dropTrailingAssign : Bool := true
  hash : String
deriving Repr, Inhabited

def fnv1a64Hex (s : String) : String := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for b in s.toUTF8 do
    h := h ^^^ b.toUInt64
    h := h * 0x100000001b3
  let digits := "0123456789abcdef".toList.toArray
  let mut out := ""
  for i in [:16] do
    let shift : UInt64 := ((15 - i) * 4).toUInt64
    let nib := ((h >>> shift) &&& 0xf).toNat
    out := out.push digits[nib]!
  return out

private def sliceRange (lines : Array String) (path : String) (startLine endLine : Nat) :
    Except String String := do
  if startLine == 0 || endLine < startLine then
    throw s!"{path}: invalid line range {startLine}-{endLine}"
  if endLine > lines.size then
    throw s!"{path}: line range {startLine}-{endLine} exceeds file length ({lines.size})"
  pure (String.intercalate "\n" (lines.extract (startLine - 1) endLine).toList)

private def stripChunkAssign (chunk : String) : String :=
  if let some pre := chunk.dropSuffix? " := by" then
    pre.toString
  else if let some pre := chunk.dropSuffix? " :=" then
    pre.toString
  else
    chunk

def slideExcerpts : Array ExcerptSpec := #[
  { id := "lifecycle"
    kind := "Theorem"
    title := "ack, Alternates, and real_settled_once"
    provenance := "Theorems"
    metaLabel := "LeanPi/LifecycleTheorems.lean:182-185, 188-192, 314-316 · axioms: [propext, Quot.sound]"
    repoPath := "LeanPi/LifecycleTheorems.lean"
    ranges := #[(182, 185), (188, 192), (314, 316)]
    dropTrailingAssign := true
    hash := "0c3e9759cb990297" }
]

private def resolveRepoFile (repoPath : String) : IO System.FilePath := do
  let candidates : List System.FilePath := [".." / repoPath, repoPath]
  for c in candidates do
    if ← c.pathExists then
      return c
  throw <| IO.userError s!"Slide excerpt source file not found: {repoPath}"

def loadVerifiedExcerpt (spec : ExcerptSpec) : IO String := do
  let filePath ← resolveRepoFile spec.repoPath
  let content ← IO.FS.readFile filePath
  let lines := (content.splitOn "\n").toArray
  let mut rawChunks : Array String := #[]
  for (a, b) in spec.ranges do
    match sliceRange lines spec.repoPath a b with
    | .ok s => rawChunks := rawChunks.push s
    | .error err => throw <| IO.userError err
  let raw := String.intercalate "\n\n" rawChunks.toList
  let actualHash := fnv1a64Hex raw
  unless actualHash == spec.hash do
    throw <| IO.userError
      s!"Slide excerpt hash mismatch for '{spec.id}' ({spec.repoPath}): expected {spec.hash}, got {actualHash}"
  let shownChunks :=
    if spec.dropTrailingAssign then rawChunks.map stripChunkAssign else rawChunks
  return String.intercalate "\n\n" shownChunks.toList

def verifyAllSlideExcerpts : IO Unit := do
  for spec in slideExcerpts do
    let _ ← loadVerifiedExcerpt spec

#eval verifyAllSlideExcerpts

/-! ## Compile-time elaboration checks against imported `LeanPi.*` declarations -/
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
  let _ := @Lifecycle.real_continue_delivers
  let _ := @Lifecycle.real_compactEnd_own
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

example (cfg : Lock.LockConfig) {s : Lock.LockClient}
    {h : List (Lock.LockEvent × Lock.LockEffect)}
    (hr : Lock.Run .real cfg s h) (e : Lock.LockEvent)
    (he : (Lock.lockStep .real cfg s e).2 = .runAction ∨
          (Lock.lockStep .real cfg s e).2 = .commit) :
    (.mkdirResult true, .record) ∈ h :=
  Lock.real_acts_after_mkdir cfg hr e he

example {s : Lock.LockClient} {h : List (Lock.LockEvent × Lock.LockEffect)}
    (hr : Lock.Run .real .auth s h) (e : Lock.LockEvent)
    (he : (Lock.lockStep .real .auth s e).2 = .commit) :
    Lock.VerifiedSince h :=
  Lock.real_commit_after_verify hr e he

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
      <desc id="s1-harness-desc">LeanPi is an AI-built, work-in-progress Lean 4.35.0 port of the Pi 1.5.2 coding agent sharing ~/.pi/agent files with Node.js Pi, with pure functions, witnesses, and step kernels inside an IO harness.</desc>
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
      <text x="1026" y="43" fill="#0f172a" font-size="12" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">One compiler builds binary &amp; proofs</text>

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
      <text x="48" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Pure code, witness, or step kernel (proved in Lean)</text>
      <rect x="384" y="482" width="16" height="16" rx="3" fill="#ffffff" stroke="#64748b" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="408" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Unverified IO shell, C shim, tool body, or external Node.js Pi</text>
      <rect x="804" y="482" width="16" height="16" rx="3" fill="#fffbeb" stroke="#d97706" stroke-width="1.2"/>
      <text x="828" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">AI-built WIP caution (DESIGN.md parity gaps)</text>
    </svg>
  </div>
</figure>
```

:::notes
Minute 1. LeanPi is an AI-built, work-in-progress Lean 4.35.0 port of the Pi 1.5.2 coding agent (`README.md:3`, `DESIGN.md:3-12, 30-38`). A coding-agent harness runs the local tool loop around a stateless model API, and LeanPi shares `~/.pi/agent` (`auth.json`, `settings.json`, `trust.json`, `.jsonl` sessions, packages) concurrently with Node.js Pi. Why Lean 4 was first picked is unrecorded (`DESIGN.md:11` originally specified plain Lean 4.35 with no proofs), yet writing the harness in Lean lets the same compiler build `leanpi` and prove theorems on the pure functions and step kernels inside it. Caution: TypeScript/JavaScript extensions are not supported, and parts of Powerline, multi-account rotation, and RPC parity remain unfinished.
:::

# Proofs cover pure gates and kernels inside an unverified IO shell

```html
<figure class="lp-diagram">
  <div class="lp-diagram-scroll">
    <svg viewBox="0 0 1184 516" role="img" aria-labelledby="s2-layers-title s2-layers-desc" xmlns="http://www.w3.org/2000/svg">
      <title id="s2-layers-title">Proved, finite-checked, and assumed boundaries</title>
      <desc id="s2-layers-desc">Unverified IO shell wrapping pure functions, private-constructor witnesses, and step kernels proved in Lean, paired with finite Veil and TLC checks and kernel-replayed SMT simulations.</desc>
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
      <text x="426" y="85" fill="#475569" font-size="10.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">35 IO spans cksum-pinned · Std.Mutex · 33 @[extern] C decls · OS mkdir/rename</text>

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

      <!-- Inner Proved Core: 3 Blue Solid Cards -->
      <!-- Card 1: Pure Functions -->
      <rect x="48" y="148" width="216" height="160" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="60" y="158" width="96" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="108" y="169" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PROVED · PURE</text>
      <text x="156" y="200" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Pure Functions</text>
      <text x="156" y="226" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">closePending (T1, T2)</text>
      <text x="156" y="248" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Session (T3, T4, R5)</text>
      <text x="156" y="270" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PackageSource (P4)</text>
      <text x="156" y="292" fill="#334155" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Arbitrary inputs</text>

      <!-- Card 2: Private Witnesses -->
      <rect x="284" y="148" width="216" height="160" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="296" y="158" width="112" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="352" y="169" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PROVED · WITNESS</text>
      <text x="392" y="200" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Private Witnesses</text>
      <text x="392" y="226" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Guard.Permit (P2)</text>
      <text x="392" y="248" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">ProjectAccess (P1)</text>
      <text x="392" y="270" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">CheckedSplice (P3)</text>
      <text x="392" y="292" fill="#334155" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Constructed only in gate</text>

      <!-- Card 3: Pure Step Kernels -->
      <rect x="520" y="148" width="216" height="160" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="532" y="158" width="108" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="586" y="169" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PROVED · KERNEL</text>
      <text x="628" y="200" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Step Kernels</text>
      <text x="628" y="226" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lifecycleStep .real</text>
      <text x="628" y="244" fill="#334155" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">L1–L5, L7, L8, R7, R8</text>
      <text x="628" y="268" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lockStep .real</text>
      <text x="628" y="286" fill="#334155" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">6 K8 history theorems</text>

      <!-- Build-time audit bar -->
      <line x1="392" y1="356" x2="392" y2="308" stroke="#475569" stroke-width="1.1" stroke-dasharray="4,3" marker-end="url(#s2-arrow)"/>
      <rect x="400" y="324" width="60" height="16" rx="2" fill="#f8fafc"/>
      <text x="430" y="336" fill="#475569" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">POLICES</text>

      <line x1="628" y1="356" x2="628" y2="308" stroke="#475569" stroke-width="1.1" stroke-dasharray="4,3" marker-end="url(#s2-arrow)"/>
      <rect x="636" y="324" width="44" height="16" rx="2" fill="#f8fafc"/>
      <text x="658" y="336" fill="#475569" font-size="9" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PINS</text>

      <rect x="48" y="356" width="688" height="76" rx="6" fill="#ffffff" stroke="#0f172a" stroke-width="1.2"/>
      <rect x="60" y="364" width="92" height="16" rx="2" fill="#f8fafc" stroke="#475569" stroke-width="0.8"/>
      <text x="106" y="375" fill="#0f172a" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">BUILD GATES</text>
      <text x="392" y="398" fill="#0f172a" font-size="14" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">LeanPi.Audit.run · LeanPi/Verified.lean · scripts/fv-check.sh</text>
      <text x="392" y="418" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">6 private ctors · 0 unsafe/implemented_by · [propext, Classical.choice, Quot.sound] · 13 mutant gates</text>

      <!-- Right Column: Veil & TLC Concurrency Models -->
      <path d="M 736,204 H 780 Q 788,204 788,196 V 132 Q 788,124 796,124 H 820" fill="none" stroke="#166534" stroke-width="1.3" marker-end="url(#s2-arrow-green)"/>
      <rect x="764" y="100" width="52" height="16" rx="2" fill="#ffffff"/>
      <text x="790" y="112" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">STEPS</text>

      <path d="M 736,256 H 780 Q 788,256 788,264 V 332 Q 788,340 796,340 H 820" fill="none" stroke="#075985" stroke-width="1.3" marker-end="url(#s2-arrow-blue)"/>
      <rect x="762" y="346" width="56" height="16" rx="2" fill="#ffffff"/>
      <text x="790" y="358" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">REFINES</text>

      <!-- Finite-Checked Box -->
      <rect x="820" y="20" width="340" height="204" rx="6" fill="#f0fdf4" stroke="#166534" stroke-width="1.4"/>
      <rect x="832" y="30" width="136" height="16" rx="2" fill="#ffffff" stroke="#166534" stroke-width="0.8"/>
      <text x="900" y="41" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">FINITE-CHECKED</text>
      <text x="990" y="72" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Veil &amp; Standalone TLC</text>
      <text x="990" y="98" fill="#166534" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">RPC #model_check: 10.46M states</text>
      <text x="990" y="118" fill="#166534" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">RPC #temporal_check: 60k &amp; 88k</text>
      <text x="990" y="138" fill="#166534" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Locks #model_check: up to 7.18M</text>
      <line x1="844" y1="154" x2="1136" y2="154" stroke="#bbf7d0" stroke-width="1"/>
      <text x="990" y="176" fill="#14532d" font-size="11" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">No TLA+ runs inside Lean:</text>
      <text x="990" y="196" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">tla/ConfigLock.tla runs in TLC (31/31)</text>

      <!-- N-Process SMT + Simulation Box -->
      <rect x="820" y="248" width="340" height="204" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="832" y="258" width="164" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="914" y="269" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PROVED · MODEL BOUNDS</text>
      <text x="990" y="300" fill="#0f172a" font-size="15" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">N-Process Lock Proofs</text>
      <text x="990" y="326" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">veil.smt.trust false (cvc5 -&gt; Lean)</text>
      <text x="990" y="346" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">355+2 VCs (K9) · 923+7 VCs (K10)</text>
      <text x="990" y="370" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K9: MaxPause &lt;= 10 (cfg/trust)</text>
      <text x="990" y="390" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K10: MaxPause &lt;= 8, no Pi refresher</text>
      <text x="990" y="414" fill="#475569" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Hand-modeled Node.js Pi 1.5.2</text>

      <!-- Legend strip -->
      <line x1="24" y1="468" x2="1160" y2="468" stroke="#e2e8f0" stroke-width="1"/>
      <rect x="24" y="482" width="16" height="16" rx="3" fill="#eff6ff" stroke="#075985" stroke-width="1.3"/>
      <text x="48" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Proved in Lean (arbitrary inputs, traces, or N processes)</text>
      <rect x="404" y="482" width="16" height="16" rx="3" fill="#f0fdf4" stroke="#166534" stroke-width="1.3"/>
      <text x="428" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Checked on finite models (Veil &amp; standalone TLC)</text>
      <rect x="756" y="482" width="16" height="16" rx="3" fill="#f8fafc" stroke="#64748b" stroke-width="1.2" stroke-dasharray="4,3"/>
      <text x="780" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Assumed or unverified (IO shell, OS, JS Pi model)</text>
    </svg>
  </div>
</figure>
```

:::notes
Minute 2. Formal verification enters through three shapes inside the `IO` binary: pure functions (`Transcript.closePending`, `Session`, `PackageSource.parse`), private-constructor witnesses (`Permit`, `ProjectAccess`, `CheckedSplice`), and two mutex-guarded step kernels (`lifecycleStep .real` and `lockStep .real`). Because Lean has indirect ways around `private mk`, `LeanPi.Audit.run` scans elaborated terms across `LeanPi.*` and `Main` at build time, while `LeanPi/Verified.lean` pins `#print axioms` and `scripts/fv-check.sh` pins 35 `IO` glue spans by `cksum`. Why Veil (`verse-lab/veil`) was chosen over alternatives is unrecorded; LeanPi uses Veil's `#model_check interpreted`, `#temporal_check`, and `#check_invariants` (`veil.smt.trust false`, reconstructing `cvc5` proofs in Lean's kernel). No TLA+ model runs inside Lean: `tla/ConfigLock.tla` was transcribed from `ConfigLock.lean` and runs outside Lean in TLC.
:::

# Worked example: `real_settled_once` and two RPC races Veil caught

:::::attr («data-bp-pair» := "lifecycle")
:::vstack
Let {name}`Lifecycle.ack` map `.started` to `some true`, `.settled _` to `some false`, and other effects to `none`.

From any state with `s.owed = 0` on any event sequence without `.abandon`, {name}`Lifecycle.real_settled_once` proves that starts and settlements strictly alternate (`Alternates s.busy`), closing race `R2`.
:::
:::::

```html
<figure class="lp-diagram">
  <div class="lp-diagram-scroll">
    <svg viewBox="0 0 1184 164" role="img" aria-labelledby="s3-races-title s3-races-desc" xmlns="http://www.w3.org/2000/svg">
      <title id="s3-races-title">Veil RPC schedule model and discovered races</title>
      <desc id="s3-races-desc">LeanPiSpec/Lifecycle.lean wraps lifecycleStep across 42 thread actions (10.46M safety states, 60,318 and 87,993 liveness states), discovering and fixing R7 and R8 while keeping R3 for Pi parity.</desc>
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
      <text x="164" y="68" fill="#0f172a" font-size="14" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">LeanPiSpec/Lifecycle.lean</text>
      <text x="164" y="92" fill="#166534" font-size="10.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">42 actions calling lifecycleStep</text>
      <text x="164" y="112" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">10,461,506 safety states (6 flags)</text>
      <text x="164" y="130" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">60,318 &amp; 87,993 liveness states (L9)</text>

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
Minute 3. `LeanPi/LifecycleTheorems.lean` proves unbounded-trace theorems on `lifecycleStep .real`: single-flight admission (`L1`), prompt/compaction exclusion (`L2`), abort stopping runs (`L3`/`L4`), queue permutation conservation up to handoff (`L5`), start/settlement alternation (`L7`, shown above), and held-bash flush before settlement (`L8`). Applying `real_settled_once` to RPC assumes `Std.Mutex` exclusion, `started` and `agent_settled` emitted inside `Queues.applyWith`, ordered stdout, and no `.abandon` write failure. Around that kernel, `LeanPiSpec/Lifecycle.lean` models RPC reader, worker, compaction, bash counter, mutex `holder`, and three lock-free flags across 42 actions: `#model_check interpreted` checks `10,461,506` states (63-bit fingerprint collision bound `< 6.0e-6`, `D13`), and `#temporal_check` checks `settles` (`L9`) on `60,318` and `87,993` explicit product states under `D14` fairness. Review races `R1`, `R2`, `R4` were confirmed and fixed (`7,354`, `42`, `50` states), `R5` and `R6` were refuted, `R7` and `R8` were discovered by Veil and fixed, and `L6`/`R3` (`steeringAcrossRuns`) stays pinned for Pi 1.5.2 parity.
:::

# Shared locks hold under stall bounds and fail next to Pi's refresher

```html
<figure class="lp-diagram">
  <div class="lp-diagram-scroll">
    <svg viewBox="0 0 1184 516" role="img" aria-labelledby="s4-locks-title s4-locks-desc" xmlns="http://www.w3.org/2000/svg">
      <title id="s4-locks-title">Shared ~/.pi/agent lock proofs, TLC checks, and K11 breach</title>
      <desc id="s4-locks-desc">Lock.lockStep .real feeds finite Veil checks cross-checked by TLC, cvc5-replayed N-process forward simulations under stall and role bounds, and the zero-stall K11 failure next to Pi's OAuth refresher.</desc>
      <defs>
        <marker id="s4-arrow-blue" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#075985"/>
        </marker>
        <marker id="s4-arrow-green" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#166534"/>
        </marker>
        <marker id="s4-arrow-red" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0, 8 3, 0 6" fill="#b91c1c"/>
        </marker>
      </defs>

      <rect width="1184" height="516" rx="6" fill="#ffffff"/>

      <!-- Connectors -->
      <path d="M 256,112 H 284 Q 292,112 292,104 V 88 Q 292,80 300,80 H 320" fill="none" stroke="#166534" stroke-width="1.3" marker-end="url(#s4-arrow-green)"/>
      <path d="M 256,204 H 284 Q 292,204 292,212 V 224 Q 292,232 300,232 H 320" fill="none" stroke="#075985" stroke-width="1.3" marker-end="url(#s4-arrow-blue)"/>

      <line x1="744" y1="80" x2="808" y2="80" stroke="#166534" stroke-width="1.3" stroke-dasharray="5,3" marker-end="url(#s4-arrow-green)"/>
      <rect x="750" y="56" width="52" height="16" rx="2" fill="#ffffff"/>
      <text x="776" y="68" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">31 RUNS</text>

      <line x1="744" y1="232" x2="808" y2="232" stroke="#075985" stroke-width="1.3" marker-end="url(#s4-arrow-blue)"/>
      <rect x="750" y="208" width="52" height="16" rx="2" fill="#ffffff"/>
      <text x="776" y="220" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PROVES</text>

      <!-- Left Anchor: lockStep .real -->
      <rect x="24" y="20" width="232" height="272" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="36" y="30" width="116" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="94" y="41" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">PURE LOCK KERNEL</text>
      <text x="140" y="76" fill="#0f172a" font-size="15.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">lockStep .real</text>
      <text x="140" y="102" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">LockConfig.config</text>
      <text x="140" y="120" fill="#334155" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">10s stale · 10 attempts</text>
      <text x="140" y="150" fill="#075985" font-size="11" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">LockConfig.auth</text>
      <text x="140" y="168" fill="#334155" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">30s stale · 2s renew</text>
      <line x1="44" y1="188" x2="236" y2="188" stroke="#bfdbfe" stroke-width="1"/>
      <text x="140" y="212" fill="#0f172a" font-size="12.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">K8: 6 Gate Theorems</text>
      <text x="140" y="232" fill="#334155" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">mkdir before act/commit;</text>
      <text x="140" y="248" fill="#334155" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">verify before auth commit</text>
      <text x="140" y="268" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">(on shell-reported stats)</text>

      <!-- Top-Middle: Finite Veil Checks -->
      <rect x="320" y="20" width="424" height="124" rx="6" fill="#f0fdf4" stroke="#166534" stroke-width="1.4"/>
      <rect x="332" y="30" width="136" height="16" rx="2" fill="#ffffff" stroke="#166534" stroke-width="0.8"/>
      <text x="400" y="41" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">VEIL #MODEL_CHECK</text>
      <text x="532" y="64" fill="#0f172a" font-size="14.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Finite Stall Thresholds (K1–K7)</text>
      <text x="532" y="88" fill="#166534" font-size="10.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Config/trust: pass &lt;= 10s (7,287 &amp; 28,047) · fail 11s</text>
      <text x="532" y="108" fill="#166534" font-size="10.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Auth (no Pi refresher): pass &lt;= 8s (5.49M) · fail 9s</text>
      <text x="532" y="128" fill="#991b1b" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Absent settings.json: fails at 0s (Pi pre-lock, K3)</text>

      <!-- Top-Right: Standalone TLC -->
      <rect x="808" y="20" width="352" height="124" rx="6" fill="#f0fdf4" stroke="#166534" stroke-width="1.4"/>
      <rect x="820" y="30" width="144" height="16" rx="2" fill="#ffffff" stroke="#166534" stroke-width="0.8"/>
      <text x="892" y="41" fill="#166534" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">TLC OUTSIDE LEAN</text>
      <text x="984" y="68" fill="#0f172a" font-size="14.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">tla/ConfigLock.tla</text>
      <text x="984" y="94" fill="#166534" font-size="10.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Exact state sets (no 63-bit hash)</text>
      <text x="984" y="114" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Matches 122 · 7,287 · 28,047</text>
      <text x="984" y="132" fill="#475569" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Config/trust only (not Auth or N-proc)</text>

      <!-- Middle-Center: SMT Replay + Forward Simulation -->
      <rect x="320" y="168" width="424" height="124" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="332" y="178" width="156" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="410" y="189" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">VEIL.SMT.TRUST FALSE</text>
      <text x="532" y="212" fill="#0f172a" font-size="14.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Kernel-Replayed SMT + Simulation</text>
      <text x="532" y="236" fill="#075985" font-size="10.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">cvc5 replayed in Lean + 9 manual Tick VCs</text>
      <text x="532" y="256" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">357 VCs (ConfigLockAll) · 930 VCs (AuthLockAll)</text>
      <text x="532" y="276" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Forward simulations to concrete N-proc systems</text>

      <!-- Middle-Right: N-Process Theorems & Bounds -->
      <rect x="808" y="168" width="352" height="124" rx="6" fill="#eff6ff" stroke="#075985" stroke-width="1.4"/>
      <rect x="820" y="178" width="128" height="16" rx="2" fill="#ffffff" stroke="#075985" stroke-width="0.8"/>
      <text x="884" y="189" fill="#075985" font-size="9" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">ANY N PROCESSES</text>
      <text x="984" y="212" fill="#0f172a" font-size="14.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">safe_production (K9, K10)</text>
      <text x="984" y="236" fill="#075985" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K9: &lt;= 10s, startExists v trustFile*</text>
      <text x="984" y="256" fill="#075985" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K10: &lt;= 8s, no Pi refresher*</text>
      <text x="984" y="276" fill="#475569" font-size="9.8" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">*1-step Pi stat+age; RmStale unreachable</text>

      <!-- Bottom Band: K11 Zero-Stall Failure Next to Pi's Refresher -->
      <rect x="24" y="316" width="1136" height="136" rx="8" fill="#fef2f2" stroke="#b91c1c" stroke-width="1.3"/>
      <rect x="44" y="308" width="448" height="16" rx="2" fill="#ffffff"/>
      <text x="268" y="320" fill="#991b1b" font-size="10" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.06em">K11 · FAILS AT 0 STALL NEXT TO PI'S OAUTH REFRESHER (TWOLEAN)</text>

      <line x1="276" y1="388" x2="316" y2="388" stroke="#b91c1c" stroke-width="1.3" marker-end="url(#s4-arrow-red)"/>
      <line x1="564" y1="388" x2="604" y2="388" stroke="#b91c1c" stroke-width="1.3" marker-end="url(#s4-arrow-red)"/>
      <line x1="852" y1="388" x2="892" y2="388" stroke="#b91c1c" stroke-width="1.3" marker-end="url(#s4-arrow-red)"/>

      <rect x="44" y="344" width="232" height="88" rx="6" fill="#ffffff" stroke="#fca5a5" stroke-width="1.1"/>
      <text x="160" y="370" fill="#7f1d1d" font-size="13" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">1. t = 0s: Pi Refresher</text>
      <text x="160" y="392" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">mkdir auth.json.lock (#1)</text>
      <text x="160" y="412" fill="#475569" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">15s async renew timer</text>

      <rect x="316" y="344" width="248" height="88" rx="6" fill="#ffffff" stroke="#fca5a5" stroke-width="1.1"/>
      <text x="440" y="370" fill="#7f1d1d" font-size="13" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">2. t = 11s: Starting Pi</text>
      <text x="440" y="392" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">10s cutoff steals #1;</text>
      <text x="440" y="412" fill="#075985" font-size="10" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">LeanPi 0 creates lock #2</text>

      <rect x="604" y="344" width="248" height="88" rx="6" fill="#ffffff" stroke="#b91c1c" stroke-width="1.3"/>
      <text x="728" y="370" fill="#991b1b" font-size="13" font-weight="700" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">3. Ownerless Pi rmdir</text>
      <text x="728" y="392" fill="#991b1b" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Pi refresher aborts &amp;</text>
      <text x="728" y="412" fill="#991b1b" font-size="10.5" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">deletes LeanPi 0's #2!</text>

      <rect x="892" y="344" width="248" height="88" rx="6" fill="#ffffff" stroke="#b91c1c" stroke-width="1.3"/>
      <text x="1016" y="370" fill="#991b1b" font-size="13" font-weight="700" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">4. Stale Unowned Commit</text>
      <text x="1016" y="392" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">LeanPi 1 creates #3; LP 0</text>
      <text x="1016" y="412" fill="#991b1b" font-size="10.5" font-weight="600" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">touches #3 &amp; renames!</text>

      <!-- Legend strip -->
      <line x1="24" y1="468" x2="1160" y2="468" stroke="#e2e8f0" stroke-width="1"/>
      <rect x="24" y="482" width="16" height="16" rx="3" fill="#eff6ff" stroke="#075985" stroke-width="1.3"/>
      <text x="48" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Lean proof (K8, K9, K10; K11 conditional freshness)</text>
      <rect x="404" y="482" width="16" height="16" rx="3" fill="#f0fdf4" stroke="#166534" stroke-width="1.3"/>
      <text x="428" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Finite Veil + standalone TLC cross-check</text>
      <rect x="732" y="482" width="16" height="16" rx="3" fill="#fef2f2" stroke="#b91c1c" stroke-width="1.3"/>
      <text x="756" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Pinned lock failures (absent settings K3; Pi refresher K1/K11)</text>
    </svg>
  </div>
</figure>
```

:::notes
Minute 4. Both programs coordinate `~/.pi/agent` edits via directory locks (`<file>.lock`). Six `K8` theorems prove `lockStep .real` ordering on shell-reported stats. Finite Veil runs (`ConfigLock`, `ConfigLockTen`, `AuthLock`, `AuthLockThreshold`) pin the 10-tick config bound (`7,287` and `28,047` states, cross-checked outside Lean by `tla/ConfigLock.tla` in TLC across all 31 config runs without 63-bit hashing), the 0-stall absent-`settings.json` bug (`K3`/`K6`, where Pi computes before locking), and the 8-tick `auth.json` bound without Pi's refresher (`5,487,352` states; continuous real-time stalls as short as `7.95 s` can still cross `10 s`). For any listed `N` processes (`∀ p, p ∈ pr.procs`), `ConfigLockAll` (`355+2` VCs) and `AuthLockAll` (`923+7` VCs) replay `cvc5` proofs in Lean's kernel (`veil.smt.trust false`) and forward-simulate to `lockStep .real`: `K9` requires `startExists ∨ trustFile ∨ piLockFirst`, disjoint writer keys, and models Pi's `stat` + `Date.now()` as one step (PR #24 review); `K10` requires `MaxPause ≤ 8`, no Pi refresher, existing `auth.json`, provider-B Pi writers, rotated tokens published before unlock, and fresh probes (`RmStale` is unreachable from an unlocked start, so `TakeoverObserved = false` is vacuous; PR #25/#26 review). Next to Pi's refresher (`K11`), `proper-lockfile`'s unchecked `rmdir` breaks `auth.json.lock` at 0 stall (`twoLean`), while direct Lean induction proves `fresh_of_conditions_production` (`[propext, Quot.sound]`) when `contBroken`, `crossMatch`, and `lateRename` stay `false`.
:::

# Coverage map and five commands to check every proof and model

```html
<figure class="lp-diagram">
  <div class="lp-diagram-scroll">
    <svg viewBox="0 0 1184 516" role="img" aria-labelledby="s5-map-title s5-map-desc" xmlns="http://www.w3.org/2000/svg">
      <title id="s5-map-title">Verification coverage map and reproduction commands</title>
      <desc id="s5-map-desc">Three-column map separating Lean-proved and Veil-checked boundaries from trusted assumptions and unverified runtime modules, followed by five commands to reproduce all checks.</desc>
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
      <text x="204" y="152" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Kernels &amp; N-Process Locks (Lean)</text>
      <text x="204" y="174" fill="#075985" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lifecycleStep (L1–L5, L7, L8) · lockStep (K8)</text>
      <text x="204" y="190" fill="#334155" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">K9 (&lt;=10s) · K10 (&lt;=8s) · K11 cond.</text>

      <rect x="44" y="214" width="320" height="80" rx="6" fill="#f0fdf4" stroke="#166534" stroke-width="1.1"/>
      <text x="204" y="238" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Bounded Schedules (Veil &amp; TLC)</text>
      <text x="204" y="260" fill="#166534" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">RPC: 10.46M safety · 60k/88k settles</text>
      <text x="204" y="278" fill="#166534" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Locks: up to 7.18M Veil · 31/31 TLC</text>

      <!-- Column 2: Trusted & Assumed -->
      <rect x="412" y="20" width="360" height="292" rx="8" fill="#f8fafc" stroke="#64748b" stroke-width="1.2" stroke-dasharray="5,4"/>
      <rect x="432" y="12" width="232" height="16" rx="2" fill="#ffffff"/>
      <text x="548" y="24" fill="#475569" font-size="10" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.08em">TRUSTED BASE &amp; ASSUMED</text>

      <rect x="432" y="42" width="320" height="74" rx="6" fill="#ffffff" stroke="#94a3b8" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="592" y="66" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Proof &amp; Model Checkers</text>
      <text x="592" y="88" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Lean 4.35 kernel + 3 standard axioms</text>
      <text x="592" y="104" fill="#475569" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Veil checkers (cvc5 is untrusted)</text>

      <rect x="432" y="128" width="320" height="74" rx="6" fill="#ffffff" stroke="#94a3b8" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="592" y="152" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Hand-Modeled Glue &amp; External Pi</text>
      <text x="592" y="174" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">35 IO spans (cksum, not proved)</text>
      <text x="592" y="190" fill="#475569" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">JS Pi 1.5.2 &amp; proper-lockfile 4.1.2</text>

      <rect x="432" y="214" width="320" height="80" rx="6" fill="#ffffff" stroke="#94a3b8" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="592" y="238" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">OS, Clock &amp; Liveness Limits</text>
      <text x="592" y="260" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Atomic mkdir/rename · 1s vs 7.95s</text>
      <text x="592" y="278" fill="#475569" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">63-bit hash &lt; 6e-6 · no lock liveness</text>

      <!-- Column 3: Not Covered -->
      <rect x="800" y="20" width="360" height="292" rx="8" fill="#fffbeb" stroke="#d97706" stroke-width="1.2" stroke-dasharray="5,4"/>
      <rect x="820" y="12" width="268" height="16" rx="2" fill="#ffffff"/>
      <text x="954" y="24" fill="#92400e" font-size="10" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.08em">NOT COVERED (TESTS &amp; REVIEW)</text>

      <rect x="820" y="42" width="320" height="74" rx="6" fill="#ffffff" stroke="#f59e0b" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="980" y="66" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Network, C Shims &amp; Terminal UI</text>
      <text x="980" y="88" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">HTTP/SSE providers · 33 C @[extern]s</text>
      <text x="980" y="104" fill="#475569" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">TUI · Powerline · OAuth server</text>

      <rect x="820" y="128" width="320" height="74" rx="6" fill="#ffffff" stroke="#f59e0b" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="980" y="152" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Tool Bodies &amp; Trust Carve-Outs</text>
      <text x="980" y="174" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">read/write/edit/bash after Permit</text>
      <text x="980" y="190" fill="#475569" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">RPC user bash · sessionDir · AGENTS.md</text>

      <rect x="820" y="214" width="320" height="80" rx="6" fill="#ffffff" stroke="#f59e0b" stroke-width="1" stroke-dasharray="4,3"/>
      <text x="980" y="238" fill="#0f172a" font-size="13.5" font-weight="600" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Filesystem Edge Cases</text>
      <text x="980" y="260" fill="#334155" font-size="10.5" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">Pre-lock auth {} · disk symlinks</text>
      <text x="980" y="278" fill="#475569" font-size="10.2" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">ftruncate writes · multi-proc sessions</text>

      <!-- Bottom Reproduction Pipeline -->
      <rect x="24" y="336" width="1136" height="116" rx="8" fill="#f8fafc" stroke="#0f172a" stroke-width="1.2"/>
      <rect x="44" y="328" width="444" height="16" rx="2" fill="#ffffff"/>
      <text x="266" y="340" fill="#0f172a" font-size="10" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle" letter-spacing="0.06em">CHECK IT YOURSELF FROM REPO ROOT (STAGE-D LINUX TIMINGS)</text>

      <line x1="232" y1="396" x2="252" y2="396" stroke="#075985" stroke-width="1.2" marker-end="url(#s5-arrow)"/>
      <line x1="456" y1="396" x2="476" y2="396" stroke="#075985" stroke-width="1.2" marker-end="url(#s5-arrow)"/>
      <line x1="680" y1="396" x2="700" y2="396" stroke="#075985" stroke-width="1.2" marker-end="url(#s5-arrow)"/>
      <line x1="912" y1="396" x2="932" y2="396" stroke="#075985" stroke-width="1.2" marker-end="url(#s5-arrow)"/>

      <rect x="40" y="358" width="192" height="76" rx="6" fill="#ffffff" stroke="#075985" stroke-width="1.1"/>
      <text x="136" y="382" fill="#075985" font-size="11" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lake build LeanPi</text>
      <text x="136" y="402" fill="#334155" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">Audit.run + Verified</text>
      <text x="136" y="420" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">25 s</text>

      <rect x="252" y="358" width="204" height="76" rx="6" fill="#ffffff" stroke="#075985" stroke-width="1.1"/>
      <text x="354" y="382" fill="#075985" font-size="11" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">scripts/fv-check.sh</text>
      <text x="354" y="402" fill="#334155" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">axioms, mutants, cksums</text>
      <text x="354" y="420" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">4 s</text>

      <rect x="476" y="358" width="204" height="76" rx="6" fill="#ffffff" stroke="#075985" stroke-width="1.1"/>
      <text x="578" y="382" fill="#075985" font-size="11" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lake build LeanPiSpec</text>
      <text x="578" y="402" fill="#334155" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">RPC Veil + K9/K10</text>
      <text x="578" y="420" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">722 s</text>

      <rect x="700" y="358" width="212" height="76" rx="6" fill="#ffffff" stroke="#166534" stroke-width="1.1"/>
      <text x="806" y="382" fill="#166534" font-size="10.5" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">lake build LeanPiSpecSlow</text>
      <text x="806" y="402" fill="#334155" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">8/9/10-tick auth search</text>
      <text x="806" y="420" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">2,025 s</text>

      <rect x="932" y="358" width="212" height="76" rx="6" fill="#ffffff" stroke="#166534" stroke-width="1.1"/>
      <text x="1038" y="382" fill="#166534" font-size="11" font-weight="700" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">scripts/tlc-check.sh</text>
      <text x="1038" y="402" fill="#334155" font-size="10" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif" text-anchor="middle">31 standalone TLC runs</text>
      <text x="1038" y="420" fill="#475569" font-size="9.8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" text-anchor="middle">21 s</text>

      <!-- Legend strip -->
      <line x1="24" y1="468" x2="1160" y2="468" stroke="#e2e8f0" stroke-width="1"/>
      <rect x="24" y="482" width="16" height="16" rx="3" fill="#eff6ff" stroke="#075985" stroke-width="1.2"/>
      <text x="48" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Proved in Lean</text>
      <rect x="176" y="482" width="16" height="16" rx="3" fill="#f0fdf4" stroke="#166534" stroke-width="1.2"/>
      <text x="200" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Finite Veil / TLC check</text>
      <rect x="372" y="482" width="16" height="16" rx="3" fill="#f8fafc" stroke="#64748b" stroke-width="1.1" stroke-dasharray="4,3"/>
      <text x="396" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Trusted / assumed</text>
      <rect x="548" y="482" width="16" height="16" rx="3" fill="#fffbeb" stroke="#d97706" stroke-width="1.1" stroke-dasharray="4,3"/>
      <text x="572" y="494" fill="#334155" font-size="12" font-family="Helvetica Neue, Segoe UI, Arial, sans-serif">Offline test suite only: LEANPI_LIVE=0 tests/run.sh &amp; tests/rpc.py --oracle</text>
    </svg>
  </div>
</figure>
```

:::notes
Minute 5. Everything outside the pure gates, witnesses, and two step kernels relies on review and tests (`LEANPI_LIVE=0 tests/run.sh`, `python3 -I tests/rpc.py --oracle`): HTTP/SSE providers, `libcurl` and 33 pinned `@[extern]` C functions, the terminal UI and Powerline, tool bodies after `Guard.Permit` and RPC's direct user `bash`, OAuth's callback server, startup `sessionDir` and `AGENTS.md`/`CLAUDE.md` outside `ProjectAccess`, pre-lock `{}` creation in `storeOAuth`, disk symlinks, `export_html` hard links, `ftruncate` partial writes, and multi-process session edits. Trusted base: Lean `4.35.0` kernel and compiler (`[propext, Classical.choice, Quot.sound]`), Veil's safety and temporal checkers (`cvc5` stays untrusted via `veil.smt.trust false`), `Std.Mutex`, and `Compat.Json.parse`. Timings shown are clean-clone Linux aarch64 wall times at stage D (`b723732`); to rebuild this deck from `docs/`, run `lake build LeanPiSlides leanpi-slides` and `lake exe leanpi-slides`.
:::
