import Verso
import VersoManual
import VersoBlueprint
import LeanPi.Lock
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

This chapter covers LeanPi's pure lock client kernel (`LeanPi/Lock.lean`), how the production `IO` shells drive it, and the finite Veil model-checking runs K1 through K7 on `main`.

:::group "lock_kernel"
The pure lock client kernel (`LeanPi/Lock.lean`) shared by `auth.json`, `settings.json`, and `trust.json`.
:::

:::group "lock_finite"
Finite Veil lock models (`ConfigLock`, `AuthLock`, and `AuthLockThreshold`) covering ledger rows K1 through K7.
:::

# The pure lock client kernel

`LeanPi/Lock.lean` puts LeanPi's client side of both directory lock protocols into one pure state machine, `Lock.lockStep`.
`Auth.withLock` (`LeanPi/Auth.lean:426-521`) drives it with `LockConfig.auth` inside an `IO.Ref`, and `Settings.withConfigLock` (`LeanPi/Settings.lean:42-94`) drives it with `LockConfig.config`.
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

The Veil lock models step LeanPi's process through two thin wrappers around `LeanPi.Lock.lockStep` in `LeanPiSpec/LockModel.lean` alongside hand-transcribed Pi processes.

::::definition "lock_model_wrappers" (parent := "lock_finite") (uses := "lock_step")
:::LeanPiDocs.rangePair "LockModel.authStep & configStep" (path := "LeanPiSpec/LockModel.lean") (startLine := 16) (endLine := 24) (hash := "bd67538d717d8177")
`authStep` calls `lockStep v .auth` directly.
`configStep attempts` calls `lockStep v` with `LockConfig.config` parameterized by `attempts` (set to `2` in `ConfigLock` to keep the finite state space small, D25).
:::
::::

# Finite checks for `settings.json` and `trust.json` (K2-K7)

`LeanPiSpec/ConfigLock.lean` models one LeanPi writer and one Pi writer (`lockSync` from `proper-lockfile` 4.1.2, D26), each writing one disjoint current-schema key under a one-second tick clock with atomic publication (D28), `attempts := 2`, zero-tick retries, and at most one process stalling for `MaxPause` whole ticks in total.
Pi's `lockSync` creates a fresh filesystem wrapper on each call, so its mtime-precision probe runs `fs.utimes` followed by `fs.stat`, and LeanPi can interleave between those two steps (D26).

::::theorem "veil_config_lock_finite" (parent := "lock_finite") (uses := "lock_model_wrappers")
:::LeanPiDocs.rangePair "ConfigLock properties & K2" (path := "LeanPiSpec/ConfigLock.lean") (startLine := 435) (endLine := 466) (hash := "7e17e578c7581812")
With two writers and `attempts := 2` under `LockVariant.real`, existing `settings.json` at zero stall (K2) passes all four safety invariants (`data_kept`, `distrust_kept`, `lean_commit_owned`, `lean_release_own`) in 122 states.
:::
:::LeanPiDocs.rangePair "ConfigLock K3 & K6 (absent settings)" (path := "LeanPiSpec/ConfigLock.lean") (startLine := 486) (endLine := 518) (hash := "e6c23cefe0c0659e")
Absent `settings.json` at zero stall (K3, K6) fails `data_kept`: Pi checks `existsSync`, sees no file, and computes its new file content *before* taking the lock, overwriting LeanPi's intervening update (D23).
Turning on the Pi-model switch `piLockFirst := true` passes in 122 states.
:::
:::LeanPiDocs.rangePair "ConfigLock K4 (present trust.json)" (path := "LeanPiSpec/ConfigLock.lean") (startLine := 555) (endLine := 562) (hash := "6922341ffbfe4d68")
Existing `trust.json` at zero stall (K4) passes in 122 states, preserving both the initial distrust value (`some false`) and LeanPi's update alongside Pi's unrelated entry.
:::
:::LeanPiDocs.rangePair "ConfigLock K5 (absent trust.json)" (path := "LeanPiSpec/ConfigLock.lean") (startLine := 582) (endLine := 589) (hash := "4a595f76a4485111")
Absent `trust.json` at zero stall (K5) also passes in 122 states because Pi's `trust.json` writer acquires the lock before reading the file.
:::
:::LeanPiDocs.rangePair "ConfigLock K7 (10/11-tick threshold)" (path := "LeanPiSpec/ConfigLock.lean") (startLine := 609) (endLine := 688) (hash := "987e241b2860b034")
For the stall threshold (K7, one process stalling for at most `MaxPause` whole ticks in total), settings-present, trust-present, and trust-absent all pass at `MaxPause := 10` (7,287 states each).
At `MaxPause := 11`, a stale takeover breaks `lean_commit_owned` and `data_kept` (and `distrust_kept` on the trust runs).
:::
::::

Two modelling limits apply to K2 through K7: each 20 ms retry costs zero model ticks, whereas in real time an already-aged lock can cross the 10-second stale cutoff during a retry (D25); and `ConfigLock.Write` publishes the whole file in one step, omitting partial-file windows after `ftruncate` in `FileIO.writeInPlace` or Pi's `writeFileSync` (D28).

# Finite checks for `auth.json` (K1)

`LeanPiSpec/AuthLock.lean` and `LeanPiSpecSlow/AuthLockThreshold.lean` model fixed mixes of one operation per active process among four roles: Pi's startup reader (`10 s` synchronous stale cutoff), Pi's writer (updating provider B), Pi's OAuth refresher (`15 s` async update timer), and LeanPi's OAuth refresher (`lockStep .real .auth`, `30 s` stale cutoff, `2 s` renewals, pre-commit ownership check).

::::theorem "veil_auth_lock_finite" (parent := "lock_finite") (uses := "lock_model_wrappers")
:::LeanPiDocs.rangePair "AuthLock invariant groups" (path := "LeanPiSpec/AuthLock.lean") (startLine := 742) (endLine := 768) (hash := "6ea5ec7c25e99205")
`AuthLock` groups its safety clauses into four toggles (`checkPi`, `checkLeanLock`, `checkLeanFresh`, `checkLeanData`) so each run can test one group in isolation.
Each breach predicate asserts that the named failure flag stays `false` (`¬ bad p CommitOwned` means process `p` never committed without owning the lock; `¬ bad p StaleCommit` means `p` never committed after losing its lock on an earlier tick).
:::
:::LeanPiDocs.rangePair "AuthLock runs 1-3 & mutation controls" (path := "LeanPiSpec/AuthLock.lean") (startLine := 772) (endLine := 871) (hash := "1e29a6ecc92ab285")
At `MaxPause := 0` in `LeanPiSpec/AuthLock.lean` (D24):

- *Run 1 (Pi alone: startup reader + writer + refresher):* fails a Pi invariant (`pi_*`) at zero stall because Pi's startup reader removes Pi's refresher lock at 11 s before Pi's 15 s update timer fires.
- *Run 2 (LeanPi + Pi startup + Pi writer, no Pi refresher):* all invariants pass in 100,096 states.
- *Run 3 (LeanPi + Pi startup + Pi refresher):* `lean_fresh_commit` passes in 774,782 states, while a LeanPi lock invariant (`lean_*`) and `no_refresh_reuse` fail at zero stall (in both counterexamples Pi's refresher loses its lock first; Pi's unchecked release removes LeanPi's lock in one trace, and both refreshers spend the same refresh token in the other).
- *Mutation controls:* turning on `skipOwnershipCheck` or `noRenewBeforeCommit` breaks `lean_fresh_commit` in Run 3; turning on `noTouch` alone still passes Run 3 freshness in 877,641 states.
:::
::::

## Stall thresholds for `auth.json`

A separate slow module, [LeanPiSpecSlow/AuthLockThreshold.lean](https://github.com/Beneficial-AI-Foundation/LeanPi/blob/55d63c96e4e0ab67b0a783becbc02b803719c0f4/LeanPiSpecSlow/AuthLockThreshold.lean#L664-L704), keeps a verbatim copy of the `AuthLock` model (checked at build time by `#guard`) and explores stall budgets with LeanPi, Pi's startup reader, and Pi's writer (one staller, no Pi refresher):

- At `MaxPause := 8` whole ticks, every Pi and LeanPi invariant passes in 5,487,352 states.
- At `MaxPause := 9`, a LeanPi lock invariant and a LeanPi data invariant fail while `lean_fresh_commit` still passes in 7,181,163 states.
- At `MaxPause := 10`, `lean_fresh_commit` fails.

Because the finite model ticks in whole seconds, its 8-tick bound does not rule out a shorter real-time failure: `DESIGN.md:27` notes that if a poll sees a lock mtime already 2.1 s old after a quick prior touch, a 7.95-second stall before the next touch can cross Pi's 10-second stale cutoff.
All finite Veil runs use 63-bit state fingerprints (collision probability below $`3 \times 10^{-6}` for the two largest auth threshold runs and below $`10^{-7}` for the smaller runs, D13).

## Work in review

Proofs for any number of processes and a TLA+ cross-check with TLC are in review in [PR #24](https://github.com/Beneficial-AI-Foundation/LeanPi/pull/24), [PR #25](https://github.com/Beneficial-AI-Foundation/LeanPi/pull/25), and [PR #26](https://github.com/Beneficial-AI-Foundation/LeanPi/pull/26), and are not part of this book.
