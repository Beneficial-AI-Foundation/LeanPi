import CODE.LeanPi.AuditCanary
import CODE.LeanPi.Auth
import CODE.LeanPi.Guard
import PROOF.LeanPiProofs.Code.LifecycleTheorems
import CODE.LeanPi.Interactive
import PROOF.LeanPiProofs.Code.TranscriptTheorems
import CODE.LeanPi.Session
import CODE.LeanPi.Lock
import PROOF.LeanPiProofs.Code.LockTheorems
import CODE.LeanPi.PackageSource
import CODE.LeanPi.Settings

/-!
# Build-time checks for verified code

The default `LeanPiVerification` target builds this module and runs these checks:

- `#print axioms` audits: each verified theorem or checker may depend only on `propext`,
  `Classical.choice` and `Quot.sound`;
- forgery tests: a witness type's private constructor cannot be used through the
  anonymous constructor from another module, and a witness type has no `Nonempty`
  instance.

The constructor audit over elaborated terms needs `Lean` and must see `CODE.LeanPi.Main`, so it
lives in the audit module `SRC/LEAN/PROOF/LeanPiProofs/Audit/ConstructorAudit.lean` instead.
-/

namespace LeanPi.Verified

/-- info: 'LeanPi.AuditCanary.mint' does not depend on any axioms -/
#guard_msgs in #print axioms AuditCanary.mint

/-- error: Invalid `⟨...⟩` notation: Constructor for `LeanPi.AuditCanary` is marked as private -/
#guard_msgs in example : AuditCanary := ⟨⟩

/-- info: 'LeanPi.PackageSource.parse_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PackageSource.parse_safe

/-- info: 'LeanPi.Guard.firstDenial_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Guard.firstDenial_none

/-- info: 'LeanPi.Guard.checkGate_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Guard.checkGate_ok

/-- info: 'LeanPi.Guard.checkGate' does not depend on any axioms -/
#guard_msgs in #print axioms Guard.checkGate

/-- error: Invalid `⟨...⟩` notation: Constructor for `LeanPi.Guard.Permit` is marked as private -/
#guard_msgs in example (c : ToolCall) : Guard.Permit c := ⟨⟩

/--
error: failed to synthesize instance of type class
  Nonempty (Guard.Permit c)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in example (c : ToolCall) : Nonempty (Guard.Permit c) := inferInstance

/-- info: 'LeanPi.Settings.projectInputs_untrusted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Settings.projectInputs_untrusted

/-- info: 'LeanPi.Settings.mintAccess_untrusted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Settings.mintAccess_untrusted

/-- error: Invalid `⟨...⟩` notation: Constructor for `LeanPi.Settings.ProjectAccess` is marked as private -/
#guard_msgs in example (root : System.FilePath) (settings : Lean.Json) : Settings.ProjectAccess :=
  ⟨root, settings⟩

/--
error: failed to synthesize instance of type class
  Nonempty Settings.ProjectAccess

Hint: Adding the command `deriving instance Nonempty for LeanPi.Settings.ProjectAccess` may allow Lean to derive the missing instance.
-/
#guard_msgs in example : Nonempty Settings.ProjectAccess := inferInstance

/-- info: 'LeanPi.Auth.checkSplice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Auth.checkSplice

/-- info: 'LeanPi.Auth.siblings_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Auth.siblings_of_check

/-- error: Invalid `⟨...⟩` notation: Constructor for `LeanPi.Auth.CheckedSplice` is marked as private -/
#guard_msgs in example (locked provider : String) (value : Option Lean.Json)
    (c : Auth.CheckedSplice locked provider value) : Auth.CheckedSplice locked provider value :=
  ⟨c.text, c.ascii, c.valid, c.lockedValid, c.frame, c.outside⟩

/--
error: failed to synthesize instance of type class
  Nonempty (Auth.CheckedSplice locked provider value)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in example (locked provider : String) (value : Option Lean.Json) :
    Nonempty (Auth.CheckedSplice locked provider value) := inferInstance

-- The run lifecycle kernel. Each row of `FV-LEDGER.md` that a theorem settles names it here.

-- ledger: L1 verdict
/-- info: 'LeanPi.Lifecycle.real_runBegin_single' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lifecycle.real_runBegin_single

-- ledger: L1 verdict
/-- info: 'LeanPi.Lifecycle.real_start_single' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lifecycle.real_start_single

-- ledger: L2 verdict
/-- info: 'LeanPi.Lifecycle.real_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lifecycle.real_exclusion

-- ledger: L3 verdict
/-- info: 'LeanPi.Lifecycle.real_abort_stops_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lifecycle.real_abort_stops_run

-- ledger: L7 verdict
/-- info: 'LeanPi.Lifecycle.real_settled_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lifecycle.real_settled_once

-- ledger: L8 verdict
/-- info: 'LeanPi.Lifecycle.real_settled_after_flush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lifecycle.real_settled_after_flush

-- ledger: R7 verdict
/-- info: 'LeanPi.Lifecycle.real_continue_delivers' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lifecycle.real_continue_delivers

-- ledger: R8 verdict
/-- info: 'LeanPi.Lifecycle.real_compactEnd_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lifecycle.real_compactEnd_own

-- Tool-call pairing and the session tree.

-- ledger: T2 verdict
/-- info: 'LeanPi.Transcript.closePending_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Transcript.closePending_paired

-- ledger: T2 verdict
/-- info: 'LeanPi.Transcript.closePending_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Transcript.closePending_kept

-- ledger: T3 verdict
/-- info: 'LeanPi.Session.insert_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Session.insert_wellFormed

-- ledger: T3 verdict
/-- info: 'LeanPi.Session.activeEntries_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Session.activeEntries_fuel

-- ledger: T4 verdict
/-- info: 'LeanPi.Session.projectEntries_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Session.projectEntries_split

-- ledger: T4 verdict
/-- info: 'LeanPi.Session.visibleEntries_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Session.visibleEntries_split

-- ledger: T4 verdict
/-- info: 'LeanPi.Session.projectEntries_noAnchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Session.projectEntries_noAnchor

-- ledger: L4 verdict
/-- info: 'LeanPi.Lifecycle.real_interrupt_clears' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lifecycle.real_interrupt_clears

-- ledger: L5 verdict
/-- info: 'LeanPi.Lifecycle.real_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lifecycle.real_conservation

-- ledger: L8 verdict
/-- info: 'LeanPi.Lifecycle.real_record_held' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lifecycle.real_record_held

-- ledger: L6 passing
/-- info: 'LeanPi.Lifecycle.reportsQueued_continuations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lifecycle.reportsQueued_continuations

-- Interactive compaction (row R6). Each command whose handler changes the session (directly, or
-- through the menu it opens) is refused while the worker runs a request or a compaction, so the
-- worker is then the only writer of the session reference.

/-- The commands whose handlers change the interactive session. -/
private def sessionCommands : List String :=
  ["/new", "/resume", "/tree", "/model", "/name", "/fork", "/thinking", "/compact", "/reload", "/trust"]

-- ledger: R6 verdict
#guard sessionCommands.all (Interactive.refusedWhileRunning true ·) &&
  sessionCommands.all (!Interactive.refusedWhileRunning false ·)

-- ledger: R6 canary
#guard Interactive.refusedWhileRunning true "/compact" && !Interactive.refusedWhileRunning true "/help"

-- ledger: R6 mutant
#guard !sessionCommands.all (Interactive.refusedWhileRunning true · (Interactive.busyCommands.erase "/name"))

-- The lock client kernel (row K8).

-- ledger: K8 verdict
/-- info: 'LeanPi.Lock.real_acts_after_mkdir' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lock.real_acts_after_mkdir

-- ledger: K8 verdict
/-- info: 'LeanPi.Lock.real_commit_after_verify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lock.real_commit_after_verify

-- ledger: K8 verdict
/-- info: 'LeanPi.Lock.releaseRemove_after_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lock.releaseRemove_after_check

-- ledger: K8 verdict
/-- info: 'LeanPi.Lock.removeStale_after_stale_stat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lock.removeStale_after_stale_stat

-- ledger: K8 verdict
/-- info: 'LeanPi.Lock.config_attempts_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lock.config_attempts_le

-- ledger: K8 verdict
/-- info: 'LeanPi.Lock.real_auth_touch_when_due' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lock.real_auth_touch_when_due

/-- error: Invalid `⟨...⟩` notation: Constructor for `LeanPi.Lifecycle.LifecycleState` is marked as private -/
#guard_msgs in example : Lifecycle.LifecycleState Nat Nat :=
  ⟨false, false, [], [], true, [], false, false, 0, false, 0⟩

/-- error: invalid {...} notation, constructor for `Lifecycle.LifecycleState` is marked as private -/
#guard_msgs in example (s : Lifecycle.LifecycleState Nat Nat) : Lifecycle.LifecycleState Nat Nat :=
  { s with busy := true }

/-- error: Invalid `⟨...⟩` notation: Constructor for `LeanPi.Lock.LockClient` is marked as private -/
#guard_msgs in example : Lock.LockClient := ⟨.action, false, 0⟩

/-- error: invalid {...} notation, constructor for `Lock.LockClient` is marked as private -/
#guard_msgs in example (s : Lock.LockClient) : Lock.LockClient := { s with phase := .action }

end LeanPi.Verified
