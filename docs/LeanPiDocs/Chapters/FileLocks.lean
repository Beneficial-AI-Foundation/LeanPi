import Verso
import VersoManual
import VersoBlueprint
import CODE.LeanPi.Lock
import PROOF.LeanPiProofs.Code.LockTheorems
import LeanPiDocs.Code
import LeanPiDocs.Diagrams

set_option verso.docstring.allowMissing true

open Verso.Genre
open Verso.Genre.Manual
open Informal
open LeanPiDocs

#doc (Manual) "Shared file locks with Pi" =>

LeanPi and Node.js Pi 1.5.2 share three JSON files in `~/.pi/agent`: `auth.json` (OAuth and API credentials), `settings.json` (preferences), and `trust.json` (repository trust decisions).
Both programs coordinate concurrent access with Pi's `mkdir` directory locks (`<file>.lock`), judged stale by directory modification time (`proper-lockfile` 4.1.2 on Pi's side).

This chapter covers LeanPi's pure lock client kernel (`SRC/LEAN/CODE/LeanPi/Lock.lean`), the finite Veil checks (K1 through K7), the unbounded theorems over every run and any finite number of processes (K8 through K11), and the TLC cross-check of the settings and trust runs.

:::group "lock_kernel"
The pure lock client kernel (`SRC/LEAN/CODE/LeanPi/Lock.lean`) shared by `auth.json`, `settings.json`, and `trust.json`.
:::

:::group "lock_finite"
Finite Veil lock models (`ConfigLock`, `ConfigLockTen`, `AuthLock`, and `AuthLockThreshold`) covering ledger rows K1 through K7, plus the TLC cross-check.
:::

:::group "lock_unbounded"
Unbounded theorems on `Lock.lockStep` (K8) and kernel-bound multi-process lock systems (K9 through K11).
:::

# The pure lock client kernel

`SRC/LEAN/CODE/LeanPi/Lock.lean` puts LeanPi's client side of both directory lock protocols into one pure state machine, `Lock.lockStep`.
`Auth.withLock` (`SRC/LEAN/CODE/LeanPi/Auth.lean:426-521`) drives it with `LockConfig.auth` inside an `IO.Ref`, and `Settings.withConfigLock` (`SRC/LEAN/CODE/LeanPi/Settings.lean:42-94`) drives it with `LockConfig.config`.
`LockClient` has a private constructor policed by `LeanPi.Audit.run` (Chapter 2), so runtime code can move a client only through `LockClient.init` and `lockStep .real`.

The `IO` shells keep the parts that are not lock decisions: cancellation checks, sleep intervals and the 30-second auth deadline, checking that a config lock path is a directory, computing lock ages, and raising or ignoring release errors (D27).
Those shell spans are checksum-pinned in `scripts/fv-check.sh` (`CITED_SPANS`).
Both shells require `.runAction` before running the locked action and `.commit` before renaming `auth.json` or writing `settings.json` or `trust.json`, so a caught lost-lock error cannot authorize a later commit.

:::LeanPiDocs.lockProofArchDiagram
:::

::::definition "lock_config" (parent := "lock_kernel") (lean := "LeanPi.Lock.LockConfig, LeanPi.Lock.LockConfig.auth, LeanPi.Lock.LockConfig.config")
:::LeanPiDocs.pair LeanPi.Lock.LockConfig -docstrings -comments
`LockConfig` sets five parameters per file kind: the stale cutoff (`staleMs`), whether the client renews while holding (`renews`), the renewal threshold (`renewMs := 2000`), an optional `mkdir` attempt cap (`maxAttempts`), and whether a commit must renew first (`renewBeforeCommit`).
:::
:::LeanPiDocs.pair LeanPi.Lock.LockConfig.auth -docstrings -comments
`LockConfig.auth` sets `staleMs := 30000`, `renews := true`, `renewBeforeCommit := true`, and `maxAttempts := none` (the shell enforces a 30-second deadline).
:::
:::LeanPiDocs.pair LeanPi.Lock.LockConfig.config -docstrings -comments
`LockConfig.config` sets `staleMs := 10000`, `renews := false`, and `maxAttempts := some 10`.
:::
::::

::::definition "lock_client" (parent := "lock_kernel") (lean := "LeanPi.Lock.LockPhase, LeanPi.Lock.LockClient, LeanPi.Lock.LockClient.init") (uses := "lock_config")
:::LeanPiDocs.pair LeanPi.Lock.LockPhase -docstrings -comments
`LockPhase` lists the 18 phases of a lock acquisition, renewal, commit, and release lifecycle.
:::
:::LeanPiDocs.pair LeanPi.Lock.LockClient -docstrings -comments
`LockClient` holds three private-constructor fields: the current `phase : LockPhase`, a flag `toCommit` recording whether the current renewal guards a commit, and `attempts`, which counts failed acquisition attempts when `cfg.maxAttempts = some limit` (staying `0` on the deadline-based `auth` path).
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
`lockStep v cfg s event` returns the next `LockClient` and a `LockEffect` telling the shell which filesystem or clock step to run next (`mkdir`, `stat`, `stat2`, `removeStale`, `wait`, `record`, `startClock`, `verify`, `sample`, `touch`, `recordTouch`, `runAction`, `commit`, `lost`, `gaveUp`, `releaseStat`, `releaseRemove`, `done`, or `none`).
:::
::::

The Veil lock models step LeanPi's process through two thin wrappers around `LeanPi.Lock.lockStep` in `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/LockModel.lean` alongside hand-transcribed Pi processes.

::::definition "lock_model_wrappers" (parent := "lock_finite") (uses := "lock_step")
:::LeanPiDocs.rangePair "LockModel.authStep & configStep" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/LockModel.lean") (startLine := 16) (endLine := 24) (hash := "bd67538d717d8177")
`authStep` calls `lockStep v .auth` directly.
`configStep attempts` calls `lockStep v` with `LockConfig.config` parameterized by `attempts` (set to `2` in `ConfigLock` to keep the finite state space small, D25).
:::
::::

# Finite checks for `settings.json` and `trust.json` (K2-K7)

`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean` models one LeanPi writer and one Pi writer (`lockSync` from `proper-lockfile` 4.1.2, D26), each writing one disjoint current-schema key under a one-second tick clock with atomic publication (D28), `attempts := 2`, zero-tick retries, and at most one process stalling for `MaxPause` whole ticks in total.
Pi's `lockSync` creates a fresh filesystem wrapper on each call, so its mtime-precision probe runs `fs.utimes` followed by `fs.stat`, and LeanPi can interleave between those two steps (D26).

::::theorem "veil_config_lock_finite" (parent := "lock_finite") (uses := "lock_model_wrappers")
:::LeanPiDocs.rangePair "ConfigLock properties & K2" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean") (startLine := 435) (endLine := 466) (hash := "7e17e578c7581812")
With two writers and `attempts := 2` under `LockVariant.real`, existing `settings.json` at zero stall (K2) passes all four safety invariants (`data_kept`, `distrust_kept`, `lean_commit_owned`, `lean_release_own`) in 122 states.
:::
:::LeanPiDocs.rangePair "ConfigLock K3 & K6 (absent settings)" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean") (startLine := 486) (endLine := 518) (hash := "e6c23cefe0c0659e")
Absent `settings.json` at zero stall (K3, K6) fails `data_kept`: Pi checks `existsSync`, sees no file, and computes its new file content *before* taking the lock, overwriting LeanPi's intervening update (D23).
Turning on the Pi-model switch `piLockFirst := true` passes in 122 states.
:::
:::LeanPiDocs.rangePair "ConfigLock K4 (present trust.json)" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean") (startLine := 555) (endLine := 562) (hash := "6922341ffbfe4d68")
Existing `trust.json` at zero stall (K4) passes in 122 states, preserving both the initial distrust value (`some false`) and LeanPi's update alongside Pi's unrelated entry.
:::
:::LeanPiDocs.rangePair "ConfigLock K5 (absent trust.json)" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean") (startLine := 582) (endLine := 589) (hash := "4a595f76a4485111")
Absent `trust.json` at zero stall (K5) also passes in 122 states because Pi's `trust.json` writer acquires the lock before reading the file.
:::
:::LeanPiDocs.rangePair "ConfigLock K7 (10/11-tick threshold)" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean") (startLine := 609) (endLine := 688) (hash := "987e241b2860b034")
For the stall threshold (K7, one process stalling for at most `MaxPause` whole ticks in total), settings-present, trust-present, and trust-absent all pass at `MaxPause := 10` (7,287 states each).
At `MaxPause := 11`, a stale takeover breaks `lean_commit_owned` and `data_kept` (and `distrust_kept` on the trust runs).
:::
::::

Two modelling limits apply to K2 through K7: each 20 ms retry costs zero model ticks, whereas in real time an already-aged lock can cross the 10-second stale cutoff during a retry (D25); and `ConfigLock.Write` publishes the whole file in one step, omitting partial-file windows after `ftruncate` in `FileIO.writeInPlace` or Pi's `writeFileSync` (D28).

# Finite checks for `auth.json` (K1)

`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean` and `SRC/LEAN/SPEC/LeanPiSpec/SECONDARY_SPECS/Slow/AuthLockThreshold.lean` model fixed mixes of one operation per active process among four roles: Pi's startup reader (`10 s` synchronous stale cutoff), Pi's writer (updating provider B), Pi's OAuth refresher (`15 s` async update timer), and LeanPi's OAuth refresher (`lockStep .real .auth`, `30 s` stale cutoff, `2 s` renewals, pre-commit ownership check).

::::theorem "veil_auth_lock_finite" (parent := "lock_finite") (uses := "lock_model_wrappers")
:::LeanPiDocs.rangePair "AuthLock invariant groups" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean") (startLine := 742) (endLine := 768) (hash := "6ea5ec7c25e99205")
`AuthLock` groups its safety clauses into four toggles (`checkPi`, `checkLeanLock`, `checkLeanFresh`, `checkLeanData`) so each run can test one group in isolation.
Each breach predicate asserts that the named failure flag stays `false` (`¬ bad p CommitOwned` means process `p` never committed without owning the lock; `¬ bad p StaleCommit` means `p` never committed after losing its lock on an earlier tick).
:::
:::LeanPiDocs.rangePair "AuthLock runs 1-3 & mutation controls" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean") (startLine := 772) (endLine := 871) (hash := "1e29a6ecc92ab285")
At `MaxPause := 0` in `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean` (D24):

- *Run 1 (Pi alone: startup reader + writer + refresher):* fails a Pi invariant (`pi_*`) at zero stall because Pi's startup reader removes Pi's refresher lock at 11 s before Pi's 15 s update timer fires.
- *Run 2 (LeanPi + Pi startup + Pi writer, no Pi refresher):* all invariants pass in 100,096 states.
- *Run 3 (LeanPi + Pi startup + Pi refresher):* `lean_fresh_commit` passes in 774,782 states, while a LeanPi lock invariant (`lean_*`) and `no_refresh_reuse` fail at zero stall (in both counterexamples Pi's refresher loses its lock first; Pi's unchecked release removes LeanPi's lock in one trace, and both refreshers spend the same refresh token in the other).
- *Mutation controls:* turning on `skipOwnershipCheck` or `noRenewBeforeCommit` breaks `lean_fresh_commit` in Run 3; turning on `noTouch` alone still passes Run 3 freshness in 877,641 states.
:::
::::

## Stall thresholds for `auth.json`

A separate slow module, {LeanPiDocs.sourceLink "SRC/LEAN/SPEC/LeanPiSpec/SECONDARY_SPECS/Slow/AuthLockThreshold.lean" (anchor := "#L664-L704")}[SRC/LEAN/SPEC/LeanPiSpec/SECONDARY_SPECS/Slow/AuthLockThreshold.lean], keeps a verbatim copy of the `AuthLock` model (checked at build time by `#guard`) and explores stall budgets with LeanPi, Pi's startup reader, and Pi's writer (one staller, no Pi refresher):

- At `MaxPause := 8` whole ticks, every Pi and LeanPi invariant passes in 5,487,352 states.
- At `MaxPause := 9`, a LeanPi lock invariant and a LeanPi data invariant fail while `lean_fresh_commit` still passes in 7,181,163 states.
- At `MaxPause := 10`, `lean_fresh_commit` fails.

Because the finite model ticks in whole seconds, its 8-tick bound does not rule out a shorter real-time failure: `DESIGN.md:27` notes that if a poll sees a lock mtime already 2.1 s old after a quick prior touch, a 7.95-second stall before the next touch can cross Pi's 10-second stale cutoff.
The explicit-state lock checks use 63-bit state fingerprints.
Assuming uniform hashing, the collision probability is below $`3 \times 10^{-6}` for the two largest auth threshold runs and below $`10^{-7}` for the smaller lock runs (D13).

# Lock kernel gates over every run (K8)

Row K8 proves six gate properties of `LeanPi.Lock.lockStep` over every event sequence from `LockClient.init`.
The evidence is six Lean theorems in `SRC/LEAN/PROOF/LeanPiProofs/Code/LockTheorems.lean`, each pinned to `[propext, Quot.sound]` in `SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean:197-219`.
Because `LockClient` has a private constructor and `lockStep` calls two private helpers (`retry` and `resume`), `Lock.lockStep_view` proves `lockStep` equal to `stepView`, the same transition function written over the client's three fields (D33).
The K8 theorems and the refinement proofs for K9 through K11 reason through `stepView`.

These theorems are about the results the `IO` shell reports to the kernel (`.mkdirResult true`, `.verifyResult true`, `.releaseResult true`, `.statResult`, `.stat2Result`, `.sampleResult`), not about which directory is on disk.
For `LockConfig.auth`, the `IO` shell reports elapsed time since the clock started after recording the lock, or since the sample that led to the last recorded touch (`lastRenewed`, `SRC/LEAN/CODE/LeanPi/Auth.lean:484-502`).

::::definition "lock_run" (parent := "lock_unbounded") (lean := "LeanPi.Lock.Run") (uses := "lock_step")
:::LeanPiDocs.pair LeanPi.Lock.Run -docstrings -comments
`Run v cfg s h` holds when some finite list of events leads from `LockClient.init` to `s` under variant `v` and configuration `cfg`, recording each `(event, effect)` pair in `h`.
:::
::::

::::theorem "thm_lock_k8_gates" (parent := "lock_unbounded") (lean := "LeanPi.Lock.real_acts_after_mkdir, LeanPi.Lock.VerifiedSince, LeanPi.Lock.real_commit_after_verify") (uses := "lock_run")
:::LeanPiDocs.pair LeanPi.Lock.real_acts_after_mkdir (part := "signature") -docstrings -comments
Under `LockVariant.real` and any `LockConfig`, the client emits `.runAction` or `.commit` only after `(.mkdirResult true, .record)` appeared in the run history `h`.
:::
:::LeanPiDocs.pair LeanPi.Lock.VerifiedSince -docstrings -comments
`VerifiedSince h` holds when `h` contains `(.verifyResult true, .sample)` followed only by steps whose effect is `.touch`, `.recordTouch`, or `.none` (no action step).
:::
:::LeanPiDocs.pair LeanPi.Lock.real_commit_after_verify (part := "signature") -docstrings -comments
Under `LockVariant.real` with `LockConfig.auth`, every `.commit` effect follows a verify that reported the lock still the client's, with only touches, recorded touches, and ignored events in between.
:::
::::

::::proof "thm_lock_k8_gates"
`real_acts_after_mkdir` specializes `acts_after_mkdir` (which needs `v.ignoreHeldLock = false`): `stepView_acting` shows `.runAction` and `.commit` occur only from a held phase, and induction over `Run` (`acquired_of_run`) shows an acquired phase is entered only via `.mkdirResult true`.
`real_commit_after_verify` specializes `commit_after_verify` (which needs `skipOwnershipCheck = false` and `noRenewBeforeCommit = false`): `stepView_commit` restricts `.commit` to a renewing phase with `toCommit = true`, and induction over `Run` (`verifiedSince_of_run`) maintains `VerifiedSince h`.
::::

::::theorem "thm_lock_k8_removal_bounds" (parent := "lock_unbounded") (lean := "LeanPi.Lock.releaseRemove_after_check, LeanPi.Lock.StaleSince, LeanPi.Lock.removeStale_after_stale_stat, LeanPi.Lock.mkdirs, LeanPi.Lock.config_attempts_le, LeanPi.Lock.real_auth_touch_when_due") (uses := "lock_run")
:::LeanPiDocs.pair LeanPi.Lock.releaseRemove_after_check (part := "signature") -docstrings -comments
For every `LockVariant` and `LockConfig`, the client emits `.releaseRemove` only from `.releaseStat` in response to `.releaseResult true`.
:::
:::LeanPiDocs.pair LeanPi.Lock.StaleSince -docstrings -comments
`StaleSince staleMs h` holds when `h` contains `(.statResult true age, .stat2)` with `staleMs < age`, followed only by ignored events (`.none`).
:::
:::LeanPiDocs.pair LeanPi.Lock.removeStale_after_stale_stat (part := "signature") -docstrings -comments
For every `LockVariant` and `LockConfig`, the client emits `.removeStale` only on `.stat2Result true` after `StaleSince cfg.staleMs h`.
:::
:::LeanPiDocs.pair LeanPi.Lock.mkdirs -docstrings -comments
`mkdirs h` counts the `.mkdir` effects emitted in history `h`.
:::
:::LeanPiDocs.pair LeanPi.Lock.config_attempts_le (part := "signature") -docstrings -comments
For every `LockVariant` with `LockConfig.config`, the client counts at most 10 attempts and emits at most 10 `.mkdir` calls (generalized by `attempts_le` for any `maxAttempts = some limit` with `limit ≥ 1`).
:::
:::LeanPiDocs.pair LeanPi.Lock.real_auth_touch_when_due (part := "signature") -docstrings -comments
Under `LockVariant.real` with `LockConfig.auth`, when the client is in `.sample` and the shell reports `2000 ≤ elapsedMs` (2 s), `lockStep` emits `.touch` and enters `.touch`.
:::
::::

::::proof "thm_lock_k8_removal_bounds"
`releaseRemove_after_check` and `real_auth_touch_when_due` follow by unfolding `stepView` through `lockStep_view`.
`removeStale_after_stale_stat` inducts over `Run` (`staleSince_of_run`) to show `.stat2` is reached only from a stale first stat and preserves `StaleSince` across ignored events.
`config_attempts_le` specializes `attempts_le`, which inducts over `Run` (`attempts_of_run`) tracking `mkdirs h = s.attempts + s.phase.tryingCount` and `s.attempts < limit` while `s.phase ≠ .failed`.
::::

Canary traces in `SRC/LEAN/PROOF/LeanPiProofs/Code/LockTraces.lean` check that production reaches config write-and-release, auth renew-touch-commit, stale removal, and ten-attempt give-up.
Mutant traces in the same file check that each `LockVariant` switch breaks its theorem: `ignoreHeldLock` runs without a successful `mkdir`, `skipOwnershipCheck` and `noRenewBeforeCommit` commit without a verifying renew, and `noTouch` skips `.touch` at 2,000 ms.
Applying K8 to production trusts Lean's kernel, the three standard axioms, and the `IO` shells acting on each returned effect (D27).

# Settings and trust locks for any number of processes (K9)

The finite runs in `ConfigLock` allow one process per run to stall for `MaxPause` ticks in total, which does not scale to an arbitrary number of processes.
Rows K9 through K11 charge stalls per *hold* and per *stat window* instead (D30):

- A *hold* runs from a successful `mkdir` through the end of release, including after the lock was replaced. Each hold may be late by at most `MaxPause` ticks. In `ConfigLockAll` and `ConfigLockKernel`, each tick charges every current holder one tick.
- A *stat window* runs from a stat that finds a lock to the clock read that judges its age (Pi: `acquireLock` then `isLockStale`, `chunk-4KSTFUIK.js:3`; LeanPi: `lockTime` then `nowMs`, `SRC/LEAN/CODE/LeanPi/Settings.lean:62-66`). Each tick charges every process in a stat window one tick, up to `MaxGap` ticks per window, and adds one to the age that process saw. A stat that finds no lock reads no clock and opens no window.
- A process in neither a hold nor a stat window may be late without limit. The clock advances only while every charged process has budget remaining.

Row K9 proves safety for `settings.json` and `trust.json` for any finite number of LeanPi and Pi writers (`type proc`), each updating its own current-schema key any number of times, under `MaxPause + MaxGap ≤ 10`.
The verdict is the Lean theorem `ConfigLockKernel.safe_production` (pinned to `[propext, Classical.choice, Quot.sound]` in `SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean:735-738`), proved in two layers:

1. `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockAll.lean` is a Veil model over an uninterpreted `type proc` that abstracts client attempt counts (any retry may give up, D34). `#check_invariants` with `veil.smt.trust false` proves its 374 preservation conditions, one for each action and clause (372 replayed from `cvc5` inside Lean's kernel and two `Tick` goals proved by hand, D32). `ConfigLockAll.reachable_invariants` composes those conditions over every reachable state (D31).
2. `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockSystem.lean` gives every LeanPi process its own `LockClient` stepped by `LockModel.configStep` (`kstep pr = lockStep .real .config` when `pr.variant = .real` and `pr.attempts = 10`) and every Pi process its own attempt counter, with each stat, clock read, and `rmdir` as separate steps. `ConfigLockKernel.refines` proves that every step of this system maps to one step of `ConfigLockAll`, so `ConfigLockKernel.safe` holds for any attempt limit and any finite list `pr.procs` that names every process (D34, D35). `safe_production` specializes it to production's ten attempts.

::::theorem "thm_lock_k9" (parent := "lock_unbounded") (uses := "lock_model_wrappers, thm_lock_k8_gates")
:::LeanPiDocs.rangePair "ConfigLockAll safety clauses" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockAll.lean") (startLine := 371) (endLine := 375) (hash := "b056f8d7287e9e86")
Under `assumption [stall_bound] MaxPause + MaxGap ≤ 10` (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockAll.lean:112`), `ConfigLockAll` proves five safety clauses over every reachable state: no clock read judges a held lock stale (`held_not_stale`), LeanPi commits only while owning the lock (`lean_commit_owned`) and removes only its own lock (`lean_release_own`), no commit drops another writer's latest entry or a starting entry when the file starts present, is a trust file, or Pi locks first (`data_kept`), and a trust file keeps its starting entries and each LeanPi writer's latest committed decision (`distrust_kept`).
:::
:::LeanPiDocs.rangePair "ConfigLockKernel.safe_production" (path := "SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean") (startLine := 726) (endLine := 738) (hash := "03386403928b8563")
If `pr.procs` lists every process, `pr.variant = .real`, `pr.attempts = 10`, and `pr.MaxPause + pr.MaxGap ≤ 10`, `ConfigLockKernel.safe_production` proves all five safety properties in every state reachable from `init pr`, where every process is idle and no lock is at the path.
It also proves `kstep pr = lockStep .real .config`, and pins its axioms to `[propext, Classical.choice, Quot.sound]`.
:::
::::

Replays on `ConfigLockKernel.step` (`SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean:775-850`) check both the canaries and the sharp boundaries of `MaxPause + MaxGap ≤ 10`:

- *Canaries.* Two LeanPi processes and a Pi process all commit with a retry and a tick (`allCommit`), and an absent trust file keeps two LeanPi decisions and a Pi decision (`trust3`).
- *Hold boundary (11 ticks).* Ten ticks of a LeanPi hold are enabled at `MaxPause = 10`, and the eleventh is not. At `MaxPause = 11`, Pi takes over the lock and LeanPi commits without its lock and drops Pi's entry (`takeover`).
- *Stat-window boundary (11 ticks).* At `MaxPause = 0`, Pi stats LeanPi 0's lock, LeanPi 0 releases, 11 ticks pass, LeanPi 1 takes a new lock, and Pi judges the age it saw stale and removes LeanPi 1's lock without a second stat (`gapTakeover`). LeanPi 1 commits without its lock even though no hold was late. At `MaxGap = 10`, the eleventh tick is not enabled.
- *Mutant and outside-hypothesis replay.* Turning on `ignoreHeldLock` lets LeanPi commit past Pi's held lock and lose data (`pastHeld`), which production blocks. Absent `settings.json` with `piLockFirst = false` reproduces K3 and K6 (`absent3`).

K9 rests on stated model and environment assumptions: Pi's writers and `lockSync` (D26) are modelled by hand, and `Settings.lean`'s shell spans are checksum-pinned.
The model assumes atomic `mkdir`, whole-second ticks, and stalls within `MaxPause` and `MaxGap` (D30).
Each writer updates one fixed key disjoint from the other writers' keys and from the starting entries, and the model tracks each writer's latest entry.
Pi's `setMany` deletes every key for a path before writing (`trust-manager.js:194-207`), so a decision for a starting entry's path is outside the model.

# The auth.json lock for any number of processes (K10, K11)

## Without Pi's refresher (K10)

Row K10 extends the `auth.json` lock verification to any finite number of LeanPi refreshers, Pi startup readers, and Pi writers (with no Pi refresher), each running any number of locked operations from a lock path that starts with no lock.
Stalls follow the per-hold and per-stat-window budget (D30, D38), with one difference from K9: a tick charges a holder only while it is *overdue* (at an instant step, a due Pi timer, a request at least 15 s old, or a LeanPi request whose poll has not yet run in the current tick), so a LeanPi refresher polling on time holds its lock across ticks at zero stall.
With LeanPi's 2 s renew, `MaxPause + MaxGap ≤ 8` keeps the age any clock read sees at most `MaxPause + 2 + MaxGap ≤ 10` seconds.
Pi's synchronous stale test needs an age above 10 s, and its asynchronous tests an age above 30 s (D38).

The verdict is the Lean theorem `AuthLockKernel.safe_production` (pinned to `[propext, Classical.choice, Quot.sound]` in `SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean:899-902`), proved by refinement (`AuthLockKernel.refines`) to the Veil model {LeanPiDocs.sourceLink "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLockAll.lean" (anchor := "#L603-L609")}[SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLockAll.lean:603-609].
In `AuthLockAll`, `#check_invariants` with `veil.smt.trust false` proves 1,023 action verification conditions (seven `Tick` goals proved by hand, D32, D38), and `AuthLockAll.reachable_invariants` ({LeanPiDocs.sourceLink "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLockAll.lean" (anchor := "#L2052-L2097")}[SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLockAll.lean:2052-2097]) composes them with the initial clauses (D31).
`AuthLockKernel.step` (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLockSystem.lean`) gives each LeanPi process its own `LockClient` stepped by `lockStep .real .auth`.
It keeps verify and `rename`, stat, clock read, and `rmdir`, and Pi's timer stat and `utimes` as separate steps, and models Pi's async adapter caching mtime precision after its first probe (D38).

::::theorem "thm_lock_k10" (parent := "lock_unbounded") (uses := "lock_model_wrappers, thm_lock_k8_gates")
:::LeanPiDocs.rangePair "AuthLockKernel.safe_production" (path := "SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean") (startLine := 889) (endLine := 902) (hash := "db3f56f82ac20123")
Suppose `pr.procs` lists every process, no process is Pi's refresher (`∀ p, pr.role p ≠ .RRefresher`), `pr.variant = .real`, and `pr.MaxPause + pr.MaxGap ≤ 8`.
Then `AuthLockKernel.safe_production` proves `ak pr = lockStep .real .auth`, and in every state reachable from `init` (no lock at the path, cold adapters, both providers' entries in `auth.json`):

- LeanPi commits only while owning the lock (`CommitOwned`), removes only its own lock (`ReleaseOwn`), never removes as stale a different lock from the one it saw (`TakeoverObserved`), and never commits after its lock was removed in an earlier tick (`StaleCommit`).
- No process judges a lock stale (`obsStale = false`) or reaches a stale removal (`pc ≠ .RmStale`), so no stale takeover occurs.
- No modelled token version is spent twice (`RefreshReuse`), no commit lowers a stored version (`Monotone`), and every commit keeps the other provider's entry (`Sibling`).
:::
::::

Replays on `AuthLockKernel.step` (`SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean:925-972`) check four schedules:

- *Multi-process canary.* Two LeanPi refreshers spend consecutive token versions with a Pi writer between them, with no breach.
- *Cached-probe canary.* A Pi writer takes the lock twice and uses its cached stat-only probe path on the second acquisition.
- *Stat-window boundary (`gapRemoves`).* With 11 ticks between a starting Pi's stat and clock read, the starting Pi removes a newer lock and LeanPi commits without its lock at zero hold stall. `MaxGap = 8` blocks that schedule.
- *Mutant (`noTouch`).* The starting Pi takes over LeanPi's untouched lock after 11 s, LeanPi's spent token version 0 is not stored, and the next refresh spends version 0 again. Production blocks that schedule.

K10 rests on stated model and environment assumptions (D30, D38):

- *Code and OS.* Pi's `auth-storage.js` and `proper-lockfile` 4.1.2 are modelled by hand, `Auth.lean` and `OAuth.lean` shell spans are checksum-pinned, `mkdir` is atomic, the clock ticks in whole seconds, and stalls satisfy `MaxPause + MaxGap ≤ 8`.
- *Initial state and adapters.* The lock path starts empty (a lock left by a crashed process is outside the model), `auth.json` exists at the start with both providers' entries, and each Pi process starts with a cold adapter (a locked read `reloadFromStorageAsync` can warm it first in Pi).
- *Data and timers.* Pi writers write only provider B, each refresh stores a new token version (real tokens also require the server to rotate the refresh token), a successful spend is published before unlock (lost responses and failed staged-file byte checks are omitted), and a Pi process starts its next operation only after its update timer finishes.

## Next to Pi's refresher (K11)

Row K11 fails on production next to Pi's refresher, paired with a passing Lean theorem stating three conditions under which LeanPi's freshness holds (D39).

At zero stall, Pi's lock client (`proper-lockfile` 4.1.2) has no owner token.
Pi's refresher runs a 15 s update timer on a 30 s lock, so a starting Pi (10 s synchronous stale cutoff) removes Pi's refresher lock after 11 s.
When Pi's refresher releases in its `finally` block, its unchecked `rmdir` removes whatever lock directory is at the path, including LeanPi's lock.
LeanPi then records or touches another process's newly created lock and commits without owning the lock, after its own lock was removed in an earlier tick.
Without Pi's refresher, a LeanPi process that stalls 9 ticks before a touch breaks the same way (`nineTicks`).
That replay shows that K10's `MaxPause` bound is sharp.

`AuthLockKernel` adds ghost lock generations (`gen`, `lockGen`, `myGen`, `recGen`, `verGen`) to track directory identity at the lock path and defines three failure conditions for a LeanPi process `p`:

- `contBroken p`: when LeanPi recorded the lock after `mkdir` or after a touch, the path was empty or held another lock generation than the one LeanPi created or last verified.
- `crossMatch p`: a verify passed on another lock generation whose mtime happened to match.
- `lateRename p`: `rename` ran in a later tick than the pre-commit verify.

::::theorem "thm_lock_k11" (parent := "lock_unbounded") (uses := "lock_model_wrappers, thm_lock_k8_gates")
:::LeanPiDocs.rangePair "AuthLockKernel K11 failing replays" (path := "SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean") (startLine := 2211) (endLine := 2222) (hash := "ef074bccbdb53a46")
*Pinned failures on `AuthLockKernel.step`.*
Two LeanPi refreshers, Pi's refresher, and a starting Pi (`twoLean`) and LeanPi, two Pi refreshers, and a starting Pi (`twoRefreshers`) both break `CommitOwned` and `StaleCommit` at zero stall.
Without Pi's refresher, LeanPi stalling 9 ticks before a touch (`nineTicks`) breaks the same way.
Every failing replay sets `contBroken 0 = true`.
:::
:::LeanPiDocs.rangePair "AuthLockKernel.fresh_of_conditions_production" (path := "SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean") (startLine := 2148) (endLine := 2158) (hash := "bac9e29ddff8d005")
*Passing theorem.*
With `pr.variant = .real` (`lockStep .real .auth`), for any finite mix of the four roles and any `MaxPause` and `MaxGap`, a LeanPi process for which `contBroken`, `crossMatch`, and `lateRename` all stay `false` never commits after its lock was removed in an earlier tick (`c.bad p .StaleCommit = false`), pinned to `[propext, Quot.sound]`.
:::
::::

A canary (`bothCommit`, `SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean:2233-2235`) shows LeanPi and Pi's refresher both committing with all three conditions holding.
The `skipOwnershipCheck` mutant (`lostBeforeVerify`, `SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean:2247-2249`) commits stale even when all three conditions hold, whereas production gives up.
K11 uses K10's initial state and timer model. Its theorem has no stall hypothesis.
K11 trusts that ghost lock generations stand for directory identity and that a Pi process starts its next operation only after its update timer finishes (D38, D39).

# Ten-attempt run and TLC cross-check

The finite runs in `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean` use `attempts := 2` (D25).
{LeanPiDocs.sourceLink "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockTen.lean" (anchor := "#L416-L421")}[SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockTen.lean:416-421] keeps a verbatim copy of `ConfigLock`'s model (enforced at build time by `#guard`) and adds one run at production's ten attempts (`attempts := 10`, settings present, 10-tick stall), which passes in 28,047 states (D41).
"Ten attempts" counts LeanPi's `mkdir` calls and Pi's outer `lockSync` attempts (`acquireLockSyncWithRetry`, `acquireTrustLockSync`).
One Pi attempt may call `mkdir` a second time after a stat that finds no lock or after a stale removal.

To cross-check Veil's explicit-state checker independently, {LeanPiDocs.sourceLink "tla/ConfigLock.tla"}[tla/ConfigLock.tla] restates `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean` by hand for TLC: one record variable `s` with the same fields as Veil's state, one TLA+ action per Veil action, and LeanPi's client written as `stepView .config` (D33, D40).
{LeanPiDocs.sourceLink "scripts/tlc-check.sh"}[scripts/tlc-check.sh] reads every live `#model_check` run and its wrapping `#guard_msgs` diagnostic from `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean` (30 runs) and `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockTen.lean` (1 run) with Lean's parser ({LeanPiDocs.sourceLink "SRC/LEAN/PROOF/LeanPiProofs/Audit/ReadModelChecks.lean"}[SRC/LEAN/PROOF/LeanPiProofs/Audit/ReadModelChecks.lean], without elaborating).
The script checks checksums on all five followed files (`SRC/LEAN/CODE/LeanPi/Lock.lean`, both Veil files, `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/LockModel.lean`, and `tla/ConfigLock.tla`) and runs TLC with the exact constants of each run.

:::LeanPiDocs.tlcCrossCheckDiagram
:::

Across all 31 runs, TLC agrees with Veil (D40):

- *Nine runs with no violation.* TLC finds no error and reports the same number of distinct states: 122 states at zero stall, 7,287 states at 10 ticks with two attempts, and 28,047 states at 10 ticks with ten attempts.
- *Twenty-two failing runs.* TLC's first reported violation is a property Veil names, and TLC violates each property Veil names when checking that property alone. Failing state counts are not compared because Veil stops at its first violating state.
- *One-way check and deadlock policy.* The property check goes one way: a property that only TLC would violate, in a state Veil does not reach, is not detected. Deadlocks follow Veil's `termination [quiet]` policy via the `quiet_at_deadlock` invariant with TLC's built-in deadlock check disabled.
- *Scope.* `scripts/tlc-check.sh` requires Java and `tla2tools.jar` (D36) and is not part of `scripts/fv-check.sh`. Agreement is independent evidence that Veil's runs explore the state spaces they report.
