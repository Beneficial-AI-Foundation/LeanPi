import Verso
import VersoManual
import VersoBlueprint
import LeanPi.Lock
import LeanPi.LockTheorems
import LeanPiDocs.Code
import LeanPiDocs.Diagrams

set_option verso.docstring.allowMissing true

open Verso.Genre
open Verso.Genre.Manual
open Informal
open LeanPiDocs

#doc (Manual) "Shared file locks with Pi, the TLA+ cross-check, and N-process refinement" =>

LeanPi and Node.js Pi 1.5.2 share three JSON files in `~/.pi/agent`: `auth.json` (OAuth and API credentials), `settings.json` (preferences), and `trust.json` (repository trust decisions).
Both programs coordinate concurrent access using Pi's `mkdir` directory locks (`<file>.lock`), judged stale by directory modification time (`proper-lockfile` 4.1.2 on Pi's side).

This chapter covers LeanPi's pure lock client kernel (`K8`), the finite Veil models and standalone TLA+/TLC cross-check (`K1` through `K7`), the unbounded-process `cvc5`-replayed invariants and refinement proofs (`K9` and `K10`), and the zero-stall failure next to Pi's OAuth refresher (`K11`).
Everything below describes the models and theorems as they stand at commit `b0579f758e121cb7902bb003b3a5c172a2d653f1`, including modelling gaps identified during review of PRs #24 through #26 that remain to be updated when that stack changes.

:::group "lock_kernel"
The pure lock client kernel (`LeanPi/Lock.lean`) and local gate theorems (`LeanPi/LockTheorems.lean`, row K8).
:::

:::group "lock_finite"
Finite Veil lock models (`ConfigLock`, `ConfigLockTen`, `AuthLock`, `AuthLockThreshold`) and the standalone TLA+/TLC cross-check (`tla/ConfigLock.tla`, rows K1-K7).
:::

:::group "lock_unbounded"
Unbounded-process Veil SMT invariants, concrete Lean simulation proofs, and K11 replays (`ConfigLockAll`, `ConfigLockKernel`, `AuthLockAll`, `AuthLockRefines`, `AuthLockKernel`, rows K9-K11).
:::

# The pure lock client kernel (K8)

`LeanPi/Lock.lean` isolates LeanPi's client side of both directory lock protocols into one pure state machine, `Lock.lockStep`.
`Auth.lockEvent` (`LeanPi/Auth.lean:429-521`) drives it with `LockConfig.auth` inside an `IO.Ref`, and `Settings.withConfigLock` (`LeanPi/Settings.lean:42-94`) drives it with `LockConfig.config`.
`LockClient` has a private constructor policed by `LeanPi.Audit.run` (Chapter 2), so runtime code can move a client only through `LockClient.init` and `lockStep .real`.

::::definition "lock_config" (parent := "lock_kernel") (lean := "LeanPi.Lock.LockConfig, LeanPi.Lock.LockConfig.auth, LeanPi.Lock.LockConfig.config")
:::LeanPiDocs.pair LeanPi.Lock.LockConfig -docstrings -comments
`LockConfig` sets five parameters per file kind: the stale cutoff (`staleMs`), whether the client renews while holding (`renews`), the renewal threshold (`renewMs := 2000`), an optional `mkdir` attempt cap (`maxAttempts`), and whether a commit must renew first (`renewBeforeCommit`).
:::
:::LeanPiDocs.pair LeanPi.Lock.LockConfig.auth -docstrings -comments
`LockConfig.auth` sets `staleMs := 30000`, `renews := true`, `renewBeforeCommit := true`, and `maxAttempts := none` (the shell enforces a deadline).
:::
:::LeanPiDocs.pair LeanPi.Lock.LockConfig.config -docstrings -comments
`LockConfig.config` sets `staleMs := 10000`, `renews := false`, and `maxAttempts := some 10`.
:::
::::

::::definition "lock_client" (parent := "lock_kernel") (lean := "LeanPi.Lock.LockPhase, LeanPi.Lock.LockClient, LeanPi.Lock.LockClient.init") (uses := "lock_config")
:::LeanPiDocs.pair LeanPi.Lock.LockPhase -docstrings -comments
`LockPhase` enumerates the 18 phases of a lock acquisition, renewal, commit, and release lifecycle.
:::
:::LeanPiDocs.pair LeanPi.Lock.LockClient -docstrings -comments
`LockClient` holds three private-constructor fields: the current `phase : LockPhase`, a flag `toCommit` recording whether the current renewal guards a commit, and `attempts`, which counts failed acquisition attempts when `cfg.maxAttempts = some limit` (and remains `0` on the unbounded `auth` retry path where `maxAttempts = none`).
:::
:::LeanPiDocs.pair LeanPi.Lock.LockClient.init -docstrings -comments
`LockClient.init` starts at `(.idle, false, 0)`.
:::
::::

::::definition "lock_step" (parent := "lock_kernel") (lean := "LeanPi.Lock.LockVariant, LeanPi.Lock.LockVariant.real, LeanPi.Lock.lockStep") (uses := "lock_client")
:::LeanPiDocs.pair LeanPi.Lock.LockVariant -docstrings -comments
`LockVariant` holds four mutant switches (`skipOwnershipCheck`, `noTouch`, `noRenewBeforeCommit`, `ignoreHeldLock`) used by model-check teeth runs.
:::
:::LeanPiDocs.pair LeanPi.Lock.LockVariant.real -docstrings -comments
Production always passes `LockVariant.real`, where all four mutant switches are `false`.
:::
:::LeanPiDocs.pair LeanPi.Lock.lockStep -docstrings -comments
`lockStep v cfg s event` returns the next `LockClient` and a `LockEffect` telling the shell what filesystem or clock operation to perform next (`mkdir`, `stat`, `stat2`, `removeStale`, `wait`, `record`, `startClock`, `verify`, `sample`, `touch`, `recordTouch`, `runAction`, `commit`, `lost`, `gaveUp`, `releaseStat`, `releaseRemove`, `done`, or `none`).
:::
::::

Because `LockClient` has a private constructor and `lockStep` uses private helpers (`retry`, `resume`), `LeanPi/LockTheorems.lean` defines a public field-wise mirror `stepView` over `LockPhase × Bool × Nat` and proves the two equal (D33).
All six `K8` theorems and the unbounded refinement proofs reason through `lockStep_view`.

::::theorem "thm_lock_step_view" (parent := "lock_kernel") (lean := "LeanPi.Lock.lockStep_view") (uses := "lock_step")
:::LeanPiDocs.pair LeanPi.Lock.lockStep_view (part := "signature") -docstrings -comments
For every `LockVariant`, `LockConfig`, `LockClient`, and `LockEvent`, `viewOf (lockStep v cfg s e) = stepView v cfg s.view e`, where `viewOf (s', eff) = (s'.view, eff)`.
:::
::::

:::proof "thm_lock_step_view"
Splits `s`, `cfg`, `toCommit`, `phase`, and `e`, unfolds the private helpers with `whnf`, and folds each branch back into `stepView`.
:::

## Six local lock-client gate theorems (K8)

Each theorem below quantifies over every `Run` history of `(LockEvent × LockEffect)` pairs starting from `LockClient.init` (or over every state for the single-step release and touch lemmas), with no bound on history length.
All six production instances are pinned to `[propext, Quot.sound]` in `LeanPi/Verified.lean:198-219`.

::::theorem "thm_acts_after_mkdir" (parent := "lock_kernel") (lean := "LeanPi.Lock.real_acts_after_mkdir") (uses := "thm_lock_step_view")
:::LeanPiDocs.pair LeanPi.Lock.real_acts_after_mkdir (part := "signature") -docstrings -comments
For every `LockConfig`, reachable run `hr : Run .real cfg s h`, and event `e`, if `lockStep .real cfg s e` returns `.runAction` or `.commit`, then `(.mkdirResult true, .record)` occurred earlier in `h`.
:::
::::

::::theorem "thm_commit_after_verify" (parent := "lock_kernel") (lean := "LeanPi.Lock.real_commit_after_verify") (uses := "thm_lock_step_view")
:::LeanPiDocs.pair LeanPi.Lock.real_commit_after_verify (part := "signature") -docstrings -comments
For every run `hr : Run .real .auth s h` and event `e`, if `lockStep .real .auth s e` returns `.commit`, then `VerifiedSince h` holds: `h` contains an earlier step `(.verifyResult true, .sample)`, and every step after it returned only `.touch`, `.recordTouch`, or `.none`.
:::
::::

::::theorem "thm_release_remove_after_check" (parent := "lock_kernel") (lean := "LeanPi.Lock.releaseRemove_after_check") (uses := "thm_lock_step_view")
:::LeanPiDocs.pair LeanPi.Lock.releaseRemove_after_check (part := "signature") -docstrings -comments
For every `LockVariant`, `LockConfig`, `LockClient`, and `LockEvent`, `lockStep v cfg s e` returns `.releaseRemove` only when `s.phase = .releaseStat` and `e = .releaseResult true`.
:::
::::

::::theorem "thm_remove_stale_after_stat" (parent := "lock_kernel") (lean := "LeanPi.Lock.removeStale_after_stale_stat") (uses := "thm_lock_step_view")
:::LeanPiDocs.pair LeanPi.Lock.removeStale_after_stale_stat (part := "signature") -docstrings -comments
For every `LockVariant`, `LockConfig`, run `hr : Run v cfg s h`, and event `e`, `lockStep v cfg s e` returns `.removeStale` only when `e = .stat2Result true` and `StaleSince cfg.staleMs h` holds (an earlier `(.statResult true age, .stat2)` with `cfg.staleMs < age` followed only by `.none` effects).
:::
::::

::::theorem "thm_config_attempts_le" (parent := "lock_kernel") (lean := "LeanPi.Lock.config_attempts_le") (uses := "thm_lock_step_view")
:::LeanPiDocs.pair LeanPi.Lock.config_attempts_le (part := "signature") -docstrings -comments
For every `LockVariant` and every run `hr : Run v .config s h`, the client counts at most 10 attempts (`s.attempts ≤ 10`) and emits at most 10 `.mkdir` effects (`mkdirs h ≤ 10`), specializing the general lemma `attempts_le` for any configuration with `cfg.maxAttempts = some limit` and `1 ≤ limit`.
:::
::::

::::theorem "thm_auth_touch_when_due" (parent := "lock_kernel") (lean := "LeanPi.Lock.real_auth_touch_when_due") (uses := "thm_lock_step_view")
:::LeanPiDocs.pair LeanPi.Lock.real_auth_touch_when_due (part := "signature") -docstrings -comments
For every `LockClient` in phase `.sample` and every reported `elapsedMs` with `2000 ≤ elapsedMs`, applying `.sampleResult elapsedMs` under `LockVariant.real` and `LockConfig.auth` emits `.touch` and enters phase `.touch`.
:::
::::

:::proof "thm_acts_after_mkdir"
Inducts on `Run` showing that any phase in `LockPhase.acquired` implies `(.mkdirResult true, .record) ∈ h`, and checks by case analysis (`stepView_acting`) that `.runAction` and `.commit` require an acquired phase.
:::

:::proof "thm_commit_after_verify"
`stepView_commit` proves `.commit` requires `s.phase.renewing = true` and `s.toCommit = true`, and `verifiedSince_of_run` proves by induction on `Run` that entering that renewing state requires `(.verifyResult true, .sample)` and staying in it emits only `.touch`, `.recordTouch`, or `.none`.
:::

:::proof "thm_release_remove_after_check"
Case analysis on `cfg`, `s.phase`, and `e` through `stepView`.
:::

:::proof "thm_remove_stale_after_stat"
Case analysis shows `.removeStale` requires `s.phase = .stat2` and `e = .stat2Result true`; `staleSince_of_run` inducts on `Run` to show `.stat2` is entered only via `(.statResult true age, .stat2)` with `cfg.staleMs < age` and ignores all other events while waiting.
:::

:::proof "thm_config_attempts_le"
Inducts on `Run` maintaining `s.attempts ≤ limit`, `s.phase ≠ .failed → s.attempts < limit`, and `mkdirs h = s.attempts + s.phase.tryingCount` (`attempts_of_run`), then instantiates `limit := 10`.
:::

:::proof "thm_auth_touch_when_due"
Unfolds `stepView` at phase `.sample` with `noTouch = false` and `renewMs = 2000 ≤ elapsedMs`.
:::

Notice what `K8` proves and what it does not prove.
These six theorems govern the kernel's reactions to the shell's reported observation events (`mkdirResult`, `verifyResult`, `releaseResult`, `statResult`, `stat2Result`, `sampleResult`).
They do not establish the identity of the directory on disk: in `Auth.lean:491-496`, the shell compares modification times, and a matching mtime can belong to a replacement directory created by another process (as K11 demonstrates).
In `Auth.lean:484`, the shell initializes `lastRenewed` once and resets it only after recording a touch; `real_auth_touch_when_due` states that from phase `.sample`, the kernel emits `.touch` whenever the shell reports `2000 ≤ elapsedMs`.

# Finite Veil models and the standalone TLA+/TLC cross-check (K1-K7)

The finite Veil lock models step LeanPi's process through two wrappers around `LeanPi.Lock.lockStep` in `LeanPiSpec/LockModel.lean` alongside hand-transcribed Pi processes, exploring fixed process mixes where each active process performs one locked operation.

::::definition "lock_model_wrappers" (parent := "lock_finite") (uses := "lock_step")
:::LeanPiDocs.sourcePair "LockModel.authStep & configStep" (path := "LeanPiSpec/LockModel.lean") (startLine := 16) (endLine := 24) (hash := "bd67538d717d8177")
`authStep` calls `lockStep v .auth` directly.
`configStep attempts` calls `lockStep v` with `LockConfig.config` parameterized by `attempts` (set to `2` in `ConfigLock` to keep the finite state space small, D25, and to production's `10` in `ConfigLockTen`, D41).
:::
::::

## `settings.json` and `trust.json` finite checks (K2-K7)

`LeanPiSpec/ConfigLock.lean` models one LeanPi writer and one Pi writer (`lockSync` from `proper-lockfile` 4.1.2, D26), each writing one disjoint current-schema key under a one-second tick clock with atomic publication (D28), zero-tick retries, and at most one process stalling for `MaxPause` whole ticks in total.

::::theorem "veil_config_lock_finite" (parent := "lock_finite") (uses := "lock_model_wrappers")
:::LeanPiDocs.sourcePair "ConfigLock properties & K2" (path := "LeanPiSpec/ConfigLock.lean") (startLine := 435) (endLine := 466) (hash := "7e17e578c7581812")
With two writers and `attempts := 2` under `LockVariant.real`, existing `settings.json` at zero stall (K2) passes all four safety invariants (`data_kept`, `distrust_kept`, `lean_commit_owned`, `lean_release_own`) in 122 states.
:::
:::LeanPiDocs.sourcePair "ConfigLock K3 & K6 (absent settings)" (path := "LeanPiSpec/ConfigLock.lean") (startLine := 486) (endLine := 510) (hash := "c97fcef5bcacc72d")
Absent `settings.json` at zero stall (K3, K6) fails `data_kept` because Pi observes no file and computes its initial write *before* locking, overwriting LeanPi's intervening update (D23).
Setting the Pi-model switch `piLockFirst := true` passes in 122 states.
:::
:::LeanPiDocs.sourcePair "ConfigLock K4 & K5 (trust.json)" (path := "LeanPiSpec/ConfigLock.lean") (startLine := 555) (endLine := 589) (hash := "49d4e4e4cef87f4f")
Existing `trust.json` (K4) and absent `trust.json` (K5) both pass in 122 states at zero stall because Pi's `trust.json` writer locks before reading.
:::
:::LeanPiDocs.sourcePair "ConfigLock K7 (10/11-tick threshold)" (path := "LeanPiSpec/ConfigLock.lean") (startLine := 609) (endLine := 688) (hash := "987e241b2860b034")
For the stall threshold (K7, one process stalling for at most `MaxPause` whole ticks in total), settings-present, trust-present, and trust-absent all pass at `MaxPause := 10` (7,287 states each) and fail `lean_commit_owned` and `data_kept` (plus `distrust_kept` on trust runs) at `MaxPause := 11` via stale takeover.
:::
::::

::::theorem "veil_config_lock_ten" (parent := "lock_finite") (uses := "veil_config_lock_finite")
:::LeanPiDocs.sourcePair "ConfigLockTen (10 attempts & body check)" (path := "LeanPiSpec/ConfigLockTen.lean") (startLine := 413) (endLine := 431) (hash := "0a974fd2789ba01e")
`LeanPiSpec/ConfigLockTen.lean` copies the model body of `ConfigLock.lean` (from the `veil module` line to `#gen_spec`, checked verbatim by `#guard`, D41) and runs `settings.json` present at `MaxPause := 10` (one staller) with `attempts := 10`: up to 10 LeanPi `mkdir` calls and up to 10 outer Pi `lockSync` attempts (inside one outer attempt, Pi can issue a second `mkdir` after an `ENOENT` stat or stale removal via `Mkdir0`).
All invariants pass in 28,047 states.
:::
::::

## Standalone TLA+ model and TLC cross-check

No TLA+ model was ported into Lean or Veil.
Instead, `tla/ConfigLock.tla` is a standalone TLA+ specification written by hand in the opposite direction (from finite `LeanPiSpec/ConfigLock.lean` to TLA+) and executed outside Lean with TLC via `scripts/tlc-check.sh` (D36, D40).

::::definition "tla_config_lock" (parent := "lock_finite") (uses := "veil_config_lock_finite, veil_config_lock_ten")
:::LeanPiDocs.sourcePair "tla/ConfigLock.tla Next & properties" (path := "tla/ConfigLock.tla") (startLine := 288) (endLine := 320) (hash := "188253902f3fc9ee")
`tla/ConfigLock.tla` defines one record variable `s`, one action per `ConfigLock.lean` action, the same safety and canary predicates, and `quiet_at_deadlock` to match Veil's `termination [quiet]` policy while TLC's built-in deadlock check is turned off.
:::
:::LeanPiDocs.sourcePair "scripts/tlc-check.sh comparison loop" (path := "scripts/tlc-check.sh") (startLine := 131) (endLine := 189) (hash := "df32bf76b9b69bc4")
`scripts/tlc-check.sh` extracts all 31 run configurations (30 in `ConfigLock.lean` plus 1 in `ConfigLockTen.lean`), invokes TLC with its own state representation and hashing, verifies that every passing run reports the same distinct-state count (`122`, `7,287`, and `28,047`), and confirms every Veil-named violation individually.
:::
::::

On failing runs, `scripts/tlc-check.sh` checks one-way agreement: it verifies each Veil-named violated invariant in isolation and accepts one of those names in TLC's combined run, so a TLC-only violation on a failing run would not be flagged by the script.
This cross-check provides an independent search whose passing distinct-state counts match Veil's and that confirms each Veil-named violation; it does not compare the two state sets or prove model equivalence, and no TLC counterpart exists for `AuthLock`, `Lifecycle`, or the unbounded proofs.

## `auth.json` finite checks (P5, K1)

`LeanPiSpec/AuthLock.lean` and `LeanPiSpecSlow/AuthLockThreshold.lean` model fixed mixes of one operation per active process among four roles: Pi's startup reader (`10 s` sync stale cutoff), Pi's writer (updating provider B), Pi's OAuth refresher (`15 s` async update timer), and LeanPi's OAuth refresher (`lockStep .real .auth`, `30 s` stale cutoff, `2 s` renewals, pre-commit verify).

::::theorem "veil_auth_lock_finite" (parent := "lock_finite") (uses := "lock_model_wrappers")
:::LeanPiDocs.sourcePair "AuthLock invariant groups" (path := "LeanPiSpec/AuthLock.lean") (startLine := 743) (endLine := 769) (hash := "95d9504e7dfbc932")
`AuthLock` groups its safety clauses into four toggles (`checkPi`, `checkLeanLock`, `checkLeanFresh`, `checkLeanData`) so each run can isolate a group.
:::
:::LeanPiDocs.sourcePair "AuthLock runs 1-3 & mutation controls" (path := "LeanPiSpec/AuthLock.lean") (startLine := 772) (endLine := 871) (hash := "1e29a6ecc92ab285")
At `MaxPause := 0` in `LeanPiSpec/AuthLock.lean`:

- *Run 1 (Pi alone: startup reader + writer + refresher):* fails a Pi invariant (`pi_*`) at zero stall because Pi's startup reader removes Pi's refresher lock at 11 s before Pi's 15 s update timer fires.
- *Run 2 (LeanPi + Pi startup + Pi writer, no Pi refresher):* all invariants pass in 100,096 states.
- *Run 3 (LeanPi + Pi startup + Pi refresher):* `lean_fresh_commit` passes in 774,782 states, while a LeanPi lock invariant (`lean_*`) and `no_refresh_reuse` fail at zero stall (in both counterexamples Pi's refresher first loses its lock; Pi's unchecked release removes LeanPi's lock in one run, and both refreshers spend the same token in the other).
- *Mutation controls:* turning on `skipOwnershipCheck` or `noRenewBeforeCommit` breaks `lean_fresh_commit` in Run 3; turning on `noTouch` alone still passes Run 3 freshness in 877,641 states.
:::
::::

::::theorem "veil_auth_lock_threshold" (parent := "lock_finite") (uses := "veil_auth_lock_finite")
:::LeanPiDocs.sourcePair "AuthLockThreshold 8/9/10-tick runs" (path := "LeanPiSpecSlow/AuthLockThreshold.lean") (startLine := 666) (endLine := 703) (hash := "d8342cc47239844d")
In `LeanPiSpecSlow/AuthLockThreshold.lean` (LeanPi + Pi startup reader + Pi writer, one staller, no Pi refresher):

- At `MaxPause := 8` whole ticks, every Pi and LeanPi invariant passes in 5,487,352 states.
- At `MaxPause := 9`, a LeanPi lock invariant and a LeanPi data invariant fail while `lean_fresh_commit` still passes in 7,181,163 states.
- At `MaxPause := 10`, `lean_fresh_commit` fails.
:::
::::

Because the finite model ticks in whole seconds, its 8-tick bound does not rule out a shorter real-time failure: `DESIGN.md:27` notes that if a poll sees a lock mtime already 2.1 s old after a quick prior touch, a 7.95-second stall before the next touch can cross Pi's 10-second stale cutoff.

# Unbounded `N`-process settings and trust proof (K9)

To lift settings and trust lock safety from two writers and one write each to any finite number of writers performing arbitrarily many operations, LeanPi splits the proof into two layers: an abstract Veil transition system over an arbitrary inhabited process type (`LeanPiSpec/ConfigLockAll.lean`) and a concrete plain-Lean system over any finite inhabited process type `P` with `[DecidableEq P]` whose LeanPi processes step `lockStep .real` (`LeanPiSpec/ConfigLockKernel.lean`).

:::LeanPiDocs.lockProofArchDiagram
:::

::::definition "config_lock_all_spec" (parent := "lock_unbounded")
:::LeanPiDocs.sourcePair "ConfigLockAll clauses & #check_invariants" (path := "LeanPiSpec/ConfigLockAll.lean") (startLine := 342) (endLine := 391) (hash := "30c64362d8b9a3d6")
`ConfigLockAll` declares an arbitrary `type proc` with per-hold stall bound `MaxPause ≤ 10`, five `safety` clauses (`held_not_stale`, `lean_commit_owned`, `lean_release_own`, `data_kept`, `distrust_kept`), and 15 strengthening `invariant` clauses.
With `set_option veil.smt.trust false`, `#check_invariants` discharges 357 verification conditions in Lean's kernel, with two hand-written `prove_veil_invariant_goal` proofs for `Tick`'s pointwise `late` updates (`late_bound` and `age_late`, D32) and the remaining conditions checked automatically by Veil and `cvc5`.
:::
::::

::::theorem "thm_config_lock_all_reachable" (parent := "lock_unbounded") (uses := "config_lock_all_spec")
:::LeanPiDocs.sourcePair "ConfigLockAll.reachable_invariants" (path := "LeanPiSpec/ConfigLockAll.lean") (startLine := 895) (endLine := 924) (hash := "2c8b4aa004a9174e")
For any inhabited process type `proc` and any inhabited program-counter type `PC` with `[PC_EnumClass PC]`, every state reachable in `ConfigLockAll.relationalTransitionSystem` satisfies all 20 clauses.
Because `#updr` does not accept the relation-update lambdas in this model (D31), `reachable_invariants` composes `initializer_clauses` and the 16 per-action `#gen_theorems` preservation lemmas directly via `RelationalTransitionSystem.invariant_of_inductive` (the opening comment at `ConfigLockAll.lean:12` still mentions `ic3_safe`, while `reachable_invariants` is the theorem that ships).
Pinned to `[propext, Classical.choice, Quot.sound]`.
:::
::::

::::theorem "thm_config_lock_refines" (parent := "lock_unbounded") (uses := "thm_config_lock_all_reachable, thm_lock_step_view")
:::LeanPiDocs.sourcePair "ConfigLockKernel.refines" (path := "LeanPiSpec/ConfigLockKernel.lean") (startLine := 950) (endLine := 961) (hash := "a49910d26987b857")
For any finite inhabited type `P` with `[DecidableEq P]` enumerated by `pr.procs` (`∀ p, p ∈ pr.procs`), with `pr.variant.ignoreHeldLock = false` and `pr.MaxPause ≤ 10`, every state `c` reachable in `ConfigLockKernel` satisfies `Coupled pr c` and abstracts via `abs c` to a reachable state of `ConfigLockAll`.
:::
::::

::::theorem "thm_config_lock_safe_production" (parent := "lock_unbounded") (uses := "thm_config_lock_refines")
:::LeanPiDocs.sourcePair "ConfigLockKernel.safe_production" (path := "LeanPiSpec/ConfigLockKernel.lean") (startLine := 995) (endLine := 1007) (hash := "81f70741864a40e6")
Under `[DecidableEq P]`, `pr.variant = .real`, `pr.attempts = 10`, exhaustive finite process list `∀ p, p ∈ pr.procs`, and per-hold stall bound `pr.MaxPause ≤ 10`, `safe_production` proves that LeanPi steps equal `lockStep .real .config` and that for every reachable concrete state `c`:

1. `c.staleSeen = false`, `c.leanNotOwned = false`, and `c.leanReleasedOther = false`;
2. if `pr.startExists = true ∨ pr.trustFile = true ∨ pr.piLockFirst = true`, then `c.dataLost = false`;
3. if `pr.trustFile = true`, then `c.initKept = true` and every committed LeanPi process's entry remains in `c.fileHas`.

Pinned to `[propext, Classical.choice, Quot.sound]`.
:::
::::

Notice the full hypotheses and open review limits of K9 at `b0579f7`:

- *Absent `settings.json` condition.* Data preservation (`c.dataLost = false`) explicitly requires `startExists ∨ trustFile ∨ piLockFirst`. When `settings.json` starts absent and Pi uses its real pre-lock computation, `ConfigLockKernel.lean:1089-1098` replays the K3/K6 lost update at zero stall.
- *Disjoint fixed writer keys.* Each modelled writer updates one fixed, disjoint current-schema key, and starting trust entries sit outside writer keys (Pi's `setMany` can replace or delete starting decisions).
- *Open modelling blocker in PR #24 review.* At `b0579f7`, `ConfigLockKernel.lean:211` combines Pi's filesystem `stat` and `Date.now()` age check into one step, whereas Pi 1.5.2 reads `mtime` first and computes age later without a second stat. A Pi waiter pausing between `stat` and `Date.now()` across a LeanPi release and re-acquisition can judge the saved mtime stale and remove the fresh lock even when `MaxPause = 0` (since ticks elapse between holds). This model is scheduled for revision to split those two steps and state the extra timing assumption.

# Unbounded `N`-process `auth.json` proof without Pi's refresher (K10)

`LeanPiSpec/AuthLockAll.lean` and `LeanPiSpec/AuthLockRefines.lean` follow the same two-layer structure for `auth.json`, covering any finite mix of LeanPi refreshers, Pi startup readers, and Pi writers (with `[DecidableEq P]`), excluding Pi's OAuth refresher (`∀ p, pr.role p ≠ .RRefresher`).

::::definition "auth_lock_all_spec" (parent := "lock_unbounded")
:::LeanPiDocs.sourcePair "AuthLockAll safety & invariant clauses" (path := "LeanPiSpec/AuthLockAll.lean") (startLine := 554) (endLine := 617) (hash := "3eb570ffb7c30227")
`AuthLockAll` declares seven `safety` clauses (`lean_commit_owned`, `lean_release_own`, `lean_takeover_observed`, `lean_fresh_commit`, `no_refresh_reuse`, `monotone`, `sibling`) and 24 strengthening `invariant` clauses under `MaxPause ≤ 8` and `no_pi_refresher`.
:::
:::LeanPiDocs.sourcePair "AuthLockAll manual Tick proofs & #check_invariants" (path := "LeanPiSpec/AuthLockAll.lean") (startLine := 619) (endLine := 677) (hash := "f3e5a2cf99911436")
With `set_option veil.smt.trust false`, `#check_invariants` discharges 930 action verification conditions in Lean's kernel, with seven hand-written `prove_veil_invariant_goal` proofs for `Tick` (`late_bound`, `age_pi`, `age_lean`, `sample_lag`, `touched_lag`, `poll_fresh`, `timer_hold`, D38) and the remaining conditions checked automatically by Veil and `cvc5`.
:::
::::

::::theorem "thm_auth_lock_all_reachable" (parent := "lock_unbounded") (uses := "auth_lock_all_spec")
:::LeanPiDocs.sourcePair "AuthLockAll.reachable_invariants" (path := "LeanPiSpec/AuthLockAll.lean") (startLine := 1900) (endLine := 1944) (hash := "74659c00a0f39f34")
For any inhabited process type `proc` and any inhabited enum carriers `Role`, `PC`, `TPC`, and `Breach` equipped with their `*_EnumClass` instances, every reachable state of `AuthLockAll.relationalTransitionSystem` satisfies all 31 clauses, composed from `initializer_clauses` and all 30 per-action preservation lemmas.
Pinned to `[propext, Classical.choice, Quot.sound]`.
:::
::::

::::theorem "thm_auth_lock_refines" (parent := "lock_unbounded") (uses := "thm_auth_lock_all_reachable, thm_lock_step_view")
:::LeanPiDocs.sourcePair "AuthLockKernel.refines" (path := "LeanPiSpec/AuthLockRefines.lean") (startLine := 816) (endLine := 829) (hash := "7427b3acffe54ee8")
For any finite inhabited `P` with `[DecidableEq P]` enumerated by `pr.procs` (`∀ p, p ∈ pr.procs`), with `pr.variant = .real`, `pr.MaxPause ≤ 8`, and no Pi refresher (`∀ p, pr.role p ≠ .RRefresher`), every reachable state `c` of `AuthLockKernel` satisfies `Coupled pr c` and abstracts to a reachable state of `AuthLockAll`.
:::
::::

::::theorem "thm_auth_lock_safe_production" (parent := "lock_unbounded") (uses := "thm_auth_lock_refines")
:::LeanPiDocs.sourcePair "AuthLockKernel.safe_production" (path := "LeanPiSpec/AuthLockRefines.lean") (startLine := 863) (endLine := 875) (hash := "58ed8e8b4ae09876")
Under `[DecidableEq P]` and the hypotheses of `refines`, `safe_production` proves that LeanPi's client steps equal `lockStep .real .auth` and that for every reachable state `c`:

1. every LeanPi process (`pr.role p = .RLean`) has `CommitOwned`, `ReleaseOwn`, `TakeoverObserved`, and `StaleCommit` equal to `false`;
2. every process `p` has `RefreshReuse`, `Monotone`, and `Sibling` equal to `false`.

Pinned to `[propext, Classical.choice, Quot.sound]`.
:::
::::

Notice the full hypotheses and open review limits of K10 at `b0579f7`:

- *Overdue-holder stall accounting.* Unlike config ticks (which charge every holder), auth ticks charge only overdue holders, so a refresh that polls on time can hold the lock across ticks at zero stall; `MaxPause ≤ 8` bounds overdue ticks per hold (`2 s` renew lag `+ 8 ≤ 10 s` sync cutoff).
- *Data and file assumptions.* The model starts with an existing `auth.json` containing both credential versions (omitting Pi's unlocked initialization of an absent file), restricts Pi writers to provider B (in reality Pi can edit or delete any provider), models refresh tokens as monotone versions (relying on provider token rotation; LeanPi accepts any nonempty returned refresh token), and assumes every successful HTTP refresh is published before unlock (no lost HTTP response or failed `checkSplice`).
- *Open modelling blockers in PR #25/#26 review.* First, `AuthLockAll.lean:567` (`dead_paths`) proves `RmStale` is unreachable from the clean initial state under K10's scheduler, so `lean_takeover_observed` holds vacuously because stale takeover never happens in the model; K10 does not cover which directory a stale takeover removes when two contenders race on an abandoned lock in production. Second, at `b0579f7`, `AuthLockKernel.lean:327` models every Pi acquisition as rewriting lock mtime during `Probe`, omitting `proper-lockfile`'s cached stat-only probe path on the async filesystem adapter during repeated acquisitions in the same Pi process.

# Failure next to Pi's refresher and conditional freshness (K11)

When Pi's OAuth refresher releases a lock whose record has not been deleted by `setLockAsCompromised`, `proper-lockfile` 4.1.2 calls `rmdir` on `auth.json.lock` without checking whether that directory is still its own lock (D39).
At zero stall in a four-process schedule on `AuthLockKernel.step`, Pi's refresher loses its lock to a starting Pi after 11 s, aborts, and removes LeanPi 0's newly created lock; LeanPi 0 then touches and records LeanPi 1's replacement lock (`contBroken`) and commits without owning the lock.

:::LeanPiDocs.twoLeanTimelineDiagram
:::

Unlike K9 and K10, the positive result in K11 does *not* invoke `AuthLockAll.reachable_invariants` or SMT reconstruction.
It is a direct Lean induction on `AuthLockKernel.Reachable` with no `MaxPause` bound, no role-exclusion premise, and no complete-list hypothesis, proving freshness alone (`StaleCommit = false`) when three ghost history flags stay `false`.

::::theorem "thm_auth_fresh_conditional" (parent := "lock_unbounded") (uses := "thm_lock_step_view")
:::LeanPiDocs.sourcePair "AuthLockKernel.fresh_of_conditions_production" (path := "LeanPiSpec/AuthLockKernel.lean") (startLine := 2598) (endLine := 2608) (hash := "bac9e29ddff8d005")
For any inhabited type `P` with `[DecidableEq P]`, any mix of roles (Pi's refresher included), and any stalls, suppose `pr.variant = .real`, `c` is reachable, `pr.role p = .RLean`, and three ghost flags are `false`:

1. `c.contBroken p = false`: every `record` saw a present lock with `lockGen = myGen p`, and every `recordTouch` saw a present lock with `lockGen = verGen p`;
2. `c.crossMatch p = false`: no passing verify saw a present lock with `lockGen ≠ recGen p`;
3. `c.lateRename p = false`: every `rename` by `p` (if any) ran in the same tick as `preVerAt p`.

Then `c.bad p .StaleCommit = false` (no commit occurred after lock loss on an earlier tick).
Pinned to `[propext, Quot.sound]` (two axioms, distinguishing it from K10).
:::
::::

::::definition "k11_breach_replays" (parent := "lock_unbounded") (uses := "thm_auth_fresh_conditional")
:::LeanPiDocs.sourcePair "K11 failing replays (twoLean, twoRefreshers, nineTicks)" (path := "LeanPiSpec/AuthLockKernel.lean") (startLine := 2640) (endLine := 2672) (hash := "8625427644944922")
Three `#guard` replays on `AuthLockKernel.step` (`Fin 4`) exhibit both `CommitOwned` and `StaleCommit` breaches with `contBroken 0 = true`:

1. `twoLean` (0 stall): two LeanPi refreshers, Pi's refresher, and a starting Pi.
2. `twoRefreshers` (0 stall): one LeanPi refresher, two Pi refreshers, and a starting Pi.
3. `nineTicks` (9 late ticks, no Pi refresher): two LeanPi refreshers and a starting Pi act (slot 2 holds an idle Pi writer), showing the 9-tick threshold on the same concrete system.
:::
::::

One additional review limit at `b0579f7`: `AuthLockKernel.lean:277` blocks a Pi process with a pending timer update from starting its next operation, omitting the interleaving where an old timer's `utimes` finishes after release and a subsequent acquisition.
An owner-token fix for `auth.json.lock` is recorded only as an open proposal in D39 because crashed-owner cleanup remains unresolved.
