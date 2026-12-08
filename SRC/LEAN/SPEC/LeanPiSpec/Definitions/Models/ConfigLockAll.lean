module

public import Veil

/-!
# The settings.json and trust.json lock, for any number of processes

This is the abstract model behind row K9 of `FV-LEDGER.md`. It has any number of LeanPi and Pi
writers (`type proc`, with the immutable relation `lean` giving each process its program), each
of which updates its own current-schema entry any number of times. `#check_invariants` proves
with `veil.smt.trust false` that the clauses below are an inductive invariant, and
`reachable_invariants`, composed from the verification conditions that `#gen_theorems` adds,
states that every reachable state satisfies every clause. `SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean` proves that the system in which
each LeanPi process runs its own `LockClient` through `LeanPi.Lock.lockStep` refines this model,
and states the result for that system.

## Code modelled

The same as `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean`: LeanPi's `Settings.withConfigLock` with the lock
kernel, Pi 1.5.2's settings writer (`dist/core/settings-manager.js:150-176`) and trust writer
(`dist/core/trust-manager.js:112-149, 194-207`), and `proper-lockfile` 4.1.2's `lockSync`
(decision D26). LeanPi's kernel decisions are abstracted here: a LeanPi step may take any branch
the kernel can take, and a process that retries may give up (`quit`) at any retry, whatever its
attempt limit.

## Model

- **Processes.** Any number. Each runs operations one after the other: `Start` begins one, and the
  release or a give-up ends it (`Idle`).
- **The lock.** `lockOn`, its age in whole ticks since its last mtime write (`lockAge`), and
  `owns p`: the lock at the path was created by `p`'s current operation. The ghost `holder` names
  that process. A lock is stale when its age exceeds 10 ticks.
- **Holds and stalls.** A hold runs from a successful `mkdir` through the end of the release
  (`holding`). The clock moves (`Tick`) only while every process in a hold has been late for fewer
  than `MaxPause` ticks in that hold (`late`), and charges each of them one tick. Both programs stat
  the lock and then read the clock to judge its age (Pi: `acquireLock` then `isLockStale`; LeanPi:
  `Settings.lean:62-66`): between a stat that found a lock and its clock read (`Clock1`) a process
  is charged too, at most `MaxGap` ticks (`gap`), and the age it saw grows with them (`seenAge`).
  A stat that finds no lock reads no clock and is not charged. Otherwise a process with no hold
  may be late without limit. `MaxPause + MaxGap ≤ 10` is an assumption.
- **The file.** Each writer's entry and the entries the file started with. `fileHas q`: the file
  holds `q`'s latest committed entry (initially no entry, which the file then has). `snapCur p q`:
  `p`'s snapshot holds `q`'s latest entry. `initKept`: the starting entries are in the file.
  `dataLost` records a commit that drops another writer's latest entry or a starting entry.

## Properties

- `held_not_stale`: no clock read judges the lock its stat saw older than 10 ticks; every lock
  at the path is held (`lock_held`), so this would be a held lock judged stale.
- `lean_commit_owned`, `lean_release_own`: LeanPi commits only while the lock is its own, and
  removes only its own lock.
- `data_kept`: with the file present at the start, a trust file, or Pi locking first, no commit
  drops another writer's latest entry or a starting entry. `distrust_kept`: in a trust file, the
  starting entries and every LeanPi decision stay in the file.
-/

set_option veil.smt.trust false

veil module ConfigLockAll

type proc

enum PC = {Idle, Check, Compute, Want, Stat1, Clock1, Stat2, RmStale, Mkdir0, Probe, ProbeStat,
  Record, Read, Write, Release, RelStat, RelRm}

-- Which program each process runs, and the run's settings.
immutable relation lean : proc → Bool
immutable individual trustFile : Bool
immutable individual startExists : Bool
immutable individual piLockFirst : Bool
immutable individual MaxPause : Nat
immutable individual MaxGap : Nat

function pc : proc → PC

-- The lock directory.
individual lockOn : Bool
individual lockAge : Nat
relation owns : proc → Bool
individual holder : proc
-- The lock seen at a first stat is still there, with the same mtime.
relation obs : proc → Bool
-- LeanPi's recorded lock time still matches the lock.
relation recMatch : proc → Bool
-- A process's last stat: whether it found a lock, and that lock's age, counted on by the ticks
-- until the process reads the clock (`Clock1`); `gap p` counts those ticks.
relation seenOn : proc → Bool
function seenAge : proc → Nat
function gap : proc → Nat

-- The file and each writer's snapshot of it.
individual fileExists : Bool
individual initKept : Bool
relation fileHas : proc → Bool
relation snapCur : proc → proc → Bool
relation snapInit : proc → Bool
relation read : proc → Bool
relation committed : proc → Bool

-- Ticks each process has been late in its current hold.
function late : proc → Nat

-- Breaches.
individual dataLost : Bool
individual leanNotOwned : Bool
individual leanReleasedOther : Bool
individual staleSeen : Bool
individual tookOver : Bool

#gen_state

assumption [stall_bound] MaxPause + MaxGap ≤ 10

/- A process is in a hold from its successful `mkdir` through the end of its release. -/
ghost relation holding (p : proc) :=
  (lean p ∧ (pc p = PC_EnumClass.Record ∨ pc p = PC_EnumClass.Read ∨ pc p = PC_EnumClass.Write ∨ pc p = PC_EnumClass.RelStat ∨ pc p = PC_EnumClass.RelRm)) ∨
  (¬ lean p ∧ (pc p = PC_EnumClass.Probe ∨ pc p = PC_EnumClass.ProbeStat ∨ pc p = PC_EnumClass.Read ∨ pc p = PC_EnumClass.Write ∨ pc p = PC_EnumClass.Release))

/- The file present at the start, a trust file, or Pi locking first: no Pi write is computed
outside the lock. -/
ghost relation lockedReads := startExists ∨ trustFile ∨ piLockFirst

after_init {
  pc P := Idle
  lockOn := false
  lockAge := 0
  owns P := false
  holder := default
  obs P := false
  recMatch P := false
  seenOn P := false
  seenAge P := 0
  gap P := 0
  fileExists := startExists
  initKept := true
  fileHas P := true
  snapCur P Q := true
  snapInit P := true
  read P := false
  committed P := false
  late P := 0
  dataLost := false
  leanNotOwned := false
  leanReleasedOther := false
  staleSeen := false
  tookOver := false
}

procedure CreateLock (p : proc) {
  lockOn := true
  lockAge := 0
  owns Q := decide (Q = p)
  holder := p
  obs Q := false
  recMatch Q := false
  late p := 0
}

procedure RemoveLock {
  lockOn := false
  lockAge := 0
  owns Q := false
  obs Q := false
  recMatch Q := false
}

/- Write the snapshot plus the writer's own entry, in place. -/
procedure Commit (p : proc) {
  if (∃ q, q ≠ p ∧ fileHas q ∧ ¬ snapCur p q) ∨ (initKept ∧ ¬ snapInit p) then
    dataLost := true
  if lean p ∧ ¬ owns p then
    leanNotOwned := true
  fileExists := true
  initKept := snapInit p
  fileHas Q := decide (Q = p) || snapCur p Q
  snapCur P Q := snapCur P Q && (decide (P = p) || decide (Q ≠ p))
  committed p := true
}

-- The clock moves; each process in a hold is charged one tick, and so is each process between a
-- stat and its clock read.
action Tick {
  require ∀ p, holding p → late p < MaxPause
  require ∀ p, pc p = Clock1 ∧ seenOn p → gap p < MaxGap
  lockAge := if lockOn then lockAge + 1 else 0
  late P := if holding P then late P + 1 else late P
  gap P := if pc P = Clock1 ∧ seenOn P then gap P + 1 else gap P
  seenAge P := if pc P = Clock1 then seenAge P + 1 else seenAge P
}

action Start (p : proc) {
  require pc p = Idle
  read p := false
  if lean p then
    pc p := Want
  else
    pc p := Check
}

/- Pi's settings writer locks first only if the file exists (`settings-manager.js:156-158`);
its trust writer always locks first. -/
action CheckFile (p : proc) {
  require pc p = Check
  if trustFile ∨ piLockFirst ∨ fileExists then
    pc p := Want
  else
    pc p := Compute
}

/- Pi's settings writer computes its update from no file, before it locks
(`settings-manager.js:156-170`: with no file, `fn` runs on no content at line 161, and the lock is
taken only at line 168, before the write). -/
action ComputeAbsent (p : proc) {
  require pc p = Compute
  snapCur p Q := ¬ committed Q
  snapInit p := ¬ startExists
  read p := true
  pc p := Want
}

/- `mkdir` the lock directory. For Pi, `Mkdir0` is the retry after a removal; when it finds the
lock held, Pi retries or gives up (`quit`). -/
action Mkdir (p : proc) (quit : Bool) {
  require pc p = Want ∨ pc p = Mkdir0
  if lean p then
    if lockOn then
      pc p := Stat1
    else
      CreateLock p
      pc p := Record
  else
    if lockOn then
      if pc p = Mkdir0 then
        pc p := if quit then Idle else Want
      else
        pc p := Stat1
    else
      CreateLock p
      pc p := Probe
}

/- The stat after `EEXIST` (Pi: `fs.stat` in `acquireLock`; LeanPi: `lockTime`,
`Settings.lean:62`). The process keeps what it saw. -/
action Stat1 (p : proc) {
  require pc p = Stat1
  if lockOn then
    obs p := true
  seenOn p := lockOn
  seenAge p := lockAge
  gap p := 0
  pc p := Clock1
}

/- The clock read that judges the seen lock (Pi: `isLockStale`, `Date.now()`; LeanPi: `nowMs`,
`Settings.lean:66`). A lock seen older than 10 ticks is stale; LeanPi then stats it again, Pi
removes whatever lock is at the path. Otherwise the process retries or gives up. -/
action Clock1 (p : proc) (quit : Bool) {
  require pc p = Clock1
  if seenOn p ∧ seenAge p > 10 then
    staleSeen := true
  if lean p then
    if seenOn p ∧ seenAge p > 10 then
      pc p := Stat2
    else
      pc p := if quit then Idle else Want
  else
    if seenOn p then
      if seenAge p > 10 then
        pc p := RmStale
      else
        pc p := if quit then Idle else Want
    else
      pc p := Mkdir0
}

/- LeanPi's second stat of a stale lock. -/
action Stat2 (p : proc) (quit : Bool) {
  require pc p = Stat2
  if lockOn ∧ obs p then
    pc p := RmStale
  else
    pc p := if quit then Idle else Want
}

action RmStale (p : proc) (quit : Bool) {
  require pc p = RmStale
  if lockOn then
    tookOver := true
    RemoveLock
  if lean p then
    pc p := if quit then Idle else Want
  else
    pc p := Mkdir0
}

/- Pi's mtime probe after `mkdir` writes the directory's mtime. -/
action ProbeWrite (p : proc) {
  require pc p = Probe
  if lockOn then
    lockAge := 0
    obs Q := false
    recMatch Q := false
    pc p := ProbeStat
  else
    pc p := Idle
}

action ProbeStat (p : proc) {
  require pc p = ProbeStat
  if lockOn then
    if read p then
      pc p := Write
    else
      pc p := Read
  else
    pc p := Idle
}

/- LeanPi records the lock's time. -/
action Record (p : proc) {
  require pc p = Record
  recMatch p := lockOn
  pc p := Read
}

action Read (p : proc) {
  require pc p = Read
  snapCur p Q := fileHas Q
  snapInit p := initKept
  read p := true
  pc p := Write
}

/- The in-place write; LeanPi then releases with a check, Pi without one. -/
action Write (p : proc) {
  require pc p = Write
  Commit p
  if lean p then
    pc p := RelStat
  else
    pc p := Release
}

/- Pi's release removes the lock without a check. -/
action Release (p : proc) {
  require pc p = Release
  if lockOn then
    RemoveLock
  pc p := Idle
}

/- LeanPi's release compares the lock's time first. -/
action RelStat (p : proc) {
  require pc p = RelStat
  if lockOn ∧ recMatch p then
    pc p := RelRm
  else
    pc p := Idle
}

action RelRm (p : proc) {
  require pc p = RelRm
  if lockOn then
    if ¬ owns p then
      leanReleasedOther := true
    RemoveLock
  pc p := Idle
}

-- The properties.
safety [held_not_stale] ¬ staleSeen
safety [lean_commit_owned] ¬ leanNotOwned
safety [lean_release_own] ¬ leanReleasedOther
safety [data_kept] lockedReads → ¬ dataLost
safety [distrust_kept] trustFile → initKept ∧ (lean P ∧ committed P → fileHas P)

-- The inductive invariant behind them.
invariant [owns_holder] owns P → lockOn ∧ P = holder
invariant [lock_held] lockOn → owns holder ∧ holding holder
invariant [holding_owns] holding P → owns P
invariant [late_bound] holding P → late P ≤ MaxPause
invariant [age_late] owns P → lockAge ≤ late P
invariant [gap_bound] pc P = PC_EnumClass.Clock1 → gap P ≤ MaxGap
invariant [seen_age] pc P = PC_EnumClass.Clock1 ∧ seenOn P → seenAge P ≤ MaxPause + gap P
invariant [no_takeover] ¬ tookOver
invariant [never_stale_path] pc P ≠ PC_EnumClass.Stat2 ∧ pc P ≠ PC_EnumClass.RmStale
invariant [lean_rec] lean P ∧ (pc P = PC_EnumClass.Read ∨ pc P = PC_EnumClass.Write ∨ pc P = PC_EnumClass.RelStat ∨ pc P = PC_EnumClass.RelRm) → recMatch P
invariant [lean_pcs] lean P → pc P ≠ PC_EnumClass.Check ∧ pc P ≠ PC_EnumClass.Compute ∧ pc P ≠ PC_EnumClass.Mkdir0 ∧ pc P ≠ PC_EnumClass.Probe ∧
  pc P ≠ PC_EnumClass.ProbeStat ∧ pc P ≠ PC_EnumClass.Release
invariant [pi_pcs] ¬ lean P → pc P ≠ PC_EnumClass.Record ∧ pc P ≠ PC_EnumClass.RelStat ∧ pc P ≠ PC_EnumClass.RelRm
invariant [exists_kept] startExists → fileExists
invariant [no_compute] lockedReads → pc P ≠ PC_EnumClass.Compute
invariant [read_written] lockedReads ∧ read P → pc P = PC_EnumClass.Write ∨ pc P = PC_EnumClass.Release ∨ pc P = PC_EnumClass.RelStat ∨
  pc P = PC_EnumClass.RelRm ∨ pc P = PC_EnumClass.Idle
invariant [file_current] lockedReads → fileHas P ∧ initKept
invariant [snap_current] lockedReads ∧ pc P = PC_EnumClass.Write → snapCur P Q ∧ snapInit P

#gen_spec

-- Veil does not rebuild cvc5's answers for these two goals as proofs (the pointwise update of
-- `late`); they are proved here.
prove_veil_invariant_goal Tick late_bound using wp by
  intro hg _ P hP
  have := hg P hP
  split <;> omega

prove_veil_invariant_goal Tick age_late using wp by
  rcases hinv with ⟨-, -, -, -, -, hoh, hlh, -, -, hal, -⟩
  intro _ _ P hP
  obtain ⟨hon, rfl⟩ := hoh P hP
  obtain ⟨-, hheld⟩ := hlh hon
  have := hal _ hP
  simp only [hon, ite_true]
  split
  · omega
  · rename_i hn
    exact absurd (by simpa using hheld) hn

#check_invariants

#gen_theorems

end ConfigLockAll

/-! ## Every reachable state satisfies every clause

`#updr` cannot pose its queries for this model (a relation assigned from another one becomes a
lambda, which its SMT translation does not take), so the theorem is composed here from the
verification conditions that `#check_invariants` proved and `#gen_theorems` added: each initial
state satisfies each clause, and each action from a state satisfying all clauses gives a state
satisfying each clause. -/

public section

namespace ConfigLockAll

open Veil

/-- A verification condition of an action, applied to one of its transitions. -/
theorem vc_step {ρ σ : Type} {m : Mode} {act : VeilM m ρ σ Unit} {assu : ρ → Prop}
    {inv post : SProp ρ σ} (h : act.meetsSpecificationIfSuccessfulAssuming assu inv post)
    {th : ρ} {s s' : σ} (ha : assu th) (hi : inv th s) (ht : act.toTransitionDerived th s s') :
    post th s' := by
  rw [← VeilM.toTransitionDerived_sound] at ht
  exact (Transition.meetsSpecificationIfSuccessful_eq act (fun th st => assu th ∧ inv th st) post).mpr
    h th s s' ⟨ha, hi⟩ ht

open Classical in
/-- All clauses, over the module's own state. -/
abbrev Clauses (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] :=
  Invariants (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)

open Classical in
theorem Tick_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC]
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (Tick.ext : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (Tick_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht,
    vc_step (Tick_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC)) ha hi ht⟩

open Classical in
theorem Start_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (Start.ext p : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (Start_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Start_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht⟩

open Classical in
theorem CheckFile_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (CheckFile.ext p : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (CheckFile_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (CheckFile_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht⟩

open Classical in
theorem ComputeAbsent_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (ComputeAbsent.ext p : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (ComputeAbsent_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ComputeAbsent_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht⟩

open Classical in
theorem Mkdir_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc) (quit : Bool)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (Mkdir.ext p quit : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (Mkdir_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Mkdir_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht⟩

open Classical in
theorem Stat1_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (Stat1.ext p : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (Stat1_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Stat1_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht⟩

open Classical in
theorem Clock1_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc) (quit : Bool)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (Clock1.ext p quit : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (Clock1_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Clock1_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht⟩

open Classical in
theorem Stat2_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc) (quit : Bool)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (Stat2.ext p quit : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (Stat2_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (Stat2_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht⟩

open Classical in
theorem RmStale_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc) (quit : Bool)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (RmStale.ext p quit : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (RmStale_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht,
    vc_step (RmStale_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p quit) ha hi ht⟩

open Classical in
theorem ProbeWrite_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (ProbeWrite.ext p : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (ProbeWrite_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeWrite_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht⟩

open Classical in
theorem ProbeStat_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (ProbeStat.ext p : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (ProbeStat_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (ProbeStat_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht⟩

open Classical in
theorem Record_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (Record.ext p : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (Record_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Record_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht⟩

open Classical in
theorem Read_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (Read.ext p : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (Read_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Read_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht⟩

open Classical in
theorem Write_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (Write.ext p : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (Write_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Write_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht⟩

open Classical in
theorem Release_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (Release.ext p : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (Release_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (Release_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht⟩

open Classical in
theorem RelStat_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (RelStat.ext p : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (RelStat_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelStat_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht⟩

open Classical in
theorem RelRm_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] (p : proc)
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ha : Assumptions (Theory proc PC) proc PC th) (hi : Clauses proc PC th s)
    (ht : (RelRm.ext p : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' :=
  ⟨vc_step (RelRm_held_not_stale (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_lean_commit_owned (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_lean_release_own (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_data_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_distrust_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_owns_holder (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_lock_held (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_holding_owns (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_late_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_age_late (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_gap_bound (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_seen_age (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_no_takeover (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_never_stale_path (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_lean_rec (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_lean_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_pi_pcs (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_exists_kept (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_no_compute (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_read_written (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_file_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht,
    vc_step (RelRm_snap_current (Theory proc PC) (State (FieldAbstractType proc PC)) proc PC (FieldAbstractType proc PC) p) ha hi ht⟩

open Classical in
/-- The initializer, from any state, gives a state satisfying every clause. Proved from the
state it writes: the initializer's verification conditions are too large to instantiate. -/
theorem initializer_clauses (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC]
    (th : Theory proc PC) (s s' : State (FieldAbstractType proc PC))
    (ht : (initializer.ext : VeilM Mode.external (Theory proc PC)
      (State (FieldAbstractType proc PC)) Unit).toTransitionDerived th s s') :
    Clauses proc PC th s' := by
  rw [initializer.ext.derived_eq] at ht
  simp only [initializer.ext.tr] at ht
  simp only [substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet,
    fieldRepresentationSetSimpPost, readFrom] at ht
  simp only [setIn] at ht
  subst ht
  simp only [Clauses, Invariants, held_not_stale, lean_commit_owned, lean_release_own, data_kept,
    distrust_kept, owns_holder, lock_held, holding_owns, late_bound, age_late, gap_bound, seen_age, no_takeover,
    never_stale_path, lean_rec, lean_pcs, pi_pcs, exists_kept, no_compute, read_written,
    file_current, snap_current]
  simp only [getFrom, readFrom, id, dsimpFieldRepresentationGet, lockedReads, holding]
  have hd := (PC_EnumClass.distinct (PC := PC))
  simp only [distinctN_cons, List.mem_cons, List.not_mem_nil] at hd
  simp_all

open Classical in
/-- Every state that `ConfigLockAll`'s transition system reaches satisfies all of its clauses. -/
theorem reachable_invariants (proc PC : Type) [Inhabited proc] [Inhabited PC] [PC_EnumClass PC] :
    (relationalTransitionSystem proc PC).Invariant (Clauses proc PC) := by
  apply RelationalTransitionSystem.invariant_of_inductive
  · intro th st ha hinit
    simp only [relationalTransitionSystem, Init] at ha hinit
    rw [← initializer.ext.derived_eq] at hinit
    exact initializer_clauses proc PC th _ st hinit
  · intro th s lbl s' ha hi ht
    simp only [relationalTransitionSystem, Next, NextAct] at ha ht
    cases lbl with
  | Tick => exact Tick_invariants proc PC th s s' ha hi ht
  | Start p => exact Start_invariants proc PC p th s s' ha hi ht
  | CheckFile p => exact CheckFile_invariants proc PC p th s s' ha hi ht
  | ComputeAbsent p => exact ComputeAbsent_invariants proc PC p th s s' ha hi ht
  | Mkdir p quit => exact Mkdir_invariants proc PC p quit th s s' ha hi ht
  | Stat1 p => exact Stat1_invariants proc PC p th s s' ha hi ht
  | Clock1 p quit => exact Clock1_invariants proc PC p quit th s s' ha hi ht
  | Stat2 p quit => exact Stat2_invariants proc PC p quit th s s' ha hi ht
  | RmStale p quit => exact RmStale_invariants proc PC p quit th s s' ha hi ht
  | ProbeWrite p => exact ProbeWrite_invariants proc PC p th s s' ha hi ht
  | ProbeStat p => exact ProbeStat_invariants proc PC p th s s' ha hi ht
  | Record p => exact Record_invariants proc PC p th s s' ha hi ht
  | Read p => exact Read_invariants proc PC p th s s' ha hi ht
  | Write p => exact Write_invariants proc PC p th s s' ha hi ht
  | Release p => exact Release_invariants proc PC p th s s' ha hi ht
  | RelStat p => exact RelStat_invariants proc PC p th s s' ha hi ht
  | RelRm p => exact RelRm_invariants proc PC p th s s' ha hi ht

/-- info: 'ConfigLockAll.reachable_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reachable_invariants

end ConfigLockAll

end
