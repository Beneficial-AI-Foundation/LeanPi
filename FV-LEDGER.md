# Verification ledger

One row per property and per candidate race that the run lifecycle, transcript, session tree and
lock work set out to check. `sh scripts/fv-check.sh` reads this table and fails if a row of an
enforced stage lacks a part. Each part is a build-time check in `LeanPi/` or `LeanPiSpec*/`,
marked by a `-- ledger: <row> <part>` comment on the line before it:

- **verdict**: for a theorem, the pinned `#print axioms` of its production instance in
  `LeanPi/Verified.lean`; for a checker, a `#guard_msgs`-pinned `#model_check` or
  `#temporal_check`; for a fixed or refuted race, the check that production passes;
- **failing**: the pinned trace on which the property fails, on production for a failing row and
  on the old behaviour for a fixed race; **passing**: the variant under which it holds;
- **canary**: a check that the states the property talks about are reached;
- **mutant**: a check that the named variant of the code-side function breaks the property.

Stage A is the run lifecycle, B the transcript and session tree, C the lock kernel. Every row is
listed from stage A; `LEDGER_STAGES` in `scripts/fv-check.sh` names the stages whose parts are
enforced.

Binding kinds: **kernel** means production changes the state only through the kernel's step
function, which the theorem or the model calls; **production function** means the theorem is
about the function production calls; **model** means a hand-written model of code outside this
repository or of a thread's control flow, citing the lines it follows (pinned by their checksums
in `CITED_SPANS`).

The kernel-state pattern check is syntactic. It does not expand type aliases.

## Rows

| Row | Stage | Property | Verdict | Evidence | Canary | Mutant | Binding | Trusted |
|---|---|---|---|---|---|---|---|---|
| L1 | A | Single flight: a second `Agent.runMessages` or RPC start is refused while a run is active | theorem: `Lifecycle.real_runBegin_single`, `Lifecycle.real_start_single` | Step lemmas over `lifecycleStep .real`; axioms pinned in `LeanPi/Verified.lean` | trace: `runBegin` twice and `start` twice are refused | `runIgnoresRunning` | kernel | `Std.Mutex` exclusion; the caller acts on the effect |
| L2 | A | An admitted RPC or interactive prompt excludes manual compaction through release | theorem: `Lifecycle.real_exclusion` | Invariant of every reachable kernel state. The model checks the same property on its RPC threads (`exclusion`, on ghost task state). Interactive admission and release are pinned at `InteractiveProvider.lean:68–70,243–253`. End notifications and command responses can follow release (D17) | trace: `start` during `compact`, and `compact` during a run, are refused | `compactIgnoresBusy` | kernel | `Std.Mutex` exclusion; the reader handles one command at a time |
| L3 | A | RPC abort preserves the queues at the abort step, prevents a settlement continuation, and makes a subsequent run-begin cancelled until the next prompt starts | theorem: `Lifecycle.real_abort_stops_run` | Step lemmas; a settlement after the recorded abort reports aborted. D2 distinguishes the worker’s in-turn drains | trace: an abort during a run with a follow-up queued | `abortForgotten` | kernel | `Std.Mutex` exclusion; `Runtime.cancelled` is lock-free (D11) |
| L4 | A | Interactive interrupt: clearing the queues and aborting leaves both queues empty and the run cancelled | theorem: `Lifecycle.real_interrupt_clears` | The terminal UI calls `clearPending` and then `abort` (`Interactive.lean`) | trace: both queues cleared, then the abort | `clearKeepsFollowUp` | kernel | the terminal UI's call order (not modelled) |
| L5 | A | Queue conservation: each occurrence is still pending, explicitly cleared or handed to the run once by a drain or continuation (D29) | theorem: `Lifecycle.real_conservation` | A permutation over any event sequence from any state | trace: queue, start, queue while busy, drain both queues, clear | `drainKeeps` | kernel | `Std.Mutex` exclusion |
| L6 | A | Continuations belong to their run: a settlement reported as not aborted leaves both queues empty | failing: a failed prompt settles as not aborted with messages queued, as in Pi | D4, D29. `steeringAcrossRuns` pins the next run draining the failed run's steering. Passing variant `Lifecycle.reportsQueued`, theorem `Lifecycle.reportsQueued_continuations` | trace: the end of a run continues with a queued follow-up | `settleIgnoresQueue` | kernel | `Std.Mutex` exclusion |
| L7 | A | Settlement order: on a working output channel an acknowledged start owns at most one settlement, and another start can follow only after that settlement | theorem: `Lifecycle.real_settled_once` | Over any RPC event sequence without `abandon` (a failed acknowledgement write). L9 checks eventual settlement under D14 | trace: two prompts start and settle in turn | `startIgnoresBusy` | kernel | effects are emitted inside the step's critical section; the output channel works |
| L8 | A | Bash records: a record that completes during a run is held, and held records are written before the run's settlement | theorem: `Lifecycle.real_record_held`, `Lifecycle.real_settled_after_flush` | Holding is a step lemma; writing is an invariant of reachable states, except after a failed write (`fail` with `writeHeld = false`), when the records stay held | trace: a record held during a run, written, then the settlement | `recordIgnoresBusy` | kernel | the session file accepts the writes |
| L9 | A | Eventual settlement: with input stopped, finite work, a provider that returns and fairly scheduled threads, every acknowledged prompt settles | checker: two `#temporal_check` runs of `LeanPiSpec/Lifecycle.lean` | Instance: run 1 has two prompts, one queued message, abort, failures and one retry; run 2 has one prompt, one queued message, one reply with tool calls, one bash command, `clear_queue` and `compact`. No state constraints; budgets bound the instance. 60318 and 87993 product states. 63-bit state fingerprints, collision bound in D13. Assumptions in D14 | model: two prompts settle | `continueWhenEmpty` | kernel and model | the threads' control flow between kernel calls (cited spans); D14's assumptions |
| R1 | A | Race: after an RPC abort, the run continues with a follow-up queued before it | fixed: confirmed, then fixed as in Pi | D2. With two prompts, one queued input, one compact and one bash, plus clear, abort, abort_retry, failure, retry and tool calls, the combined run checks ordering, abort, flush, nonempty continuation, exclusion and retry cancellation (10461506 states; collision bound in D13). `tests/rpc.py` now checks that the follow-up stays queued. Split-abort trace: start, queued follow-up, cancellation flag, settle takes the follow-up, kernel abort. In production the kernel abort precedes the flag and settle leaves the follow-up queued | model: a run aborted while busy settles | `abortForgotten` | kernel and model | as L3 |
| R2 | A | Race: a failed prompt's settlement lands after the next prompt is acknowledged | fixed: confirmed, then fixed as in Pi | D3. No deterministic macOS replay: the window lies between two statements of the failing task. Model trace of the old behaviour: prompt, start, turn throws, fail clears busy, prompt, start, then the old settlement | trace: two prompts start and settle in turn | `startIgnoresBusy` | kernel and model | as L7 |
| R3 | A | Race: an error escaping the agent call leaves a message queued during its run, with a settlement reported as not aborted | failing: confirmed on production and kept, as in Pi | D4. Model trace: follow-up queued, prompt, start, turn throws, fail, settled as not aborted | trace: the end of a run continues with a queued follow-up | `settleIgnoresQueue` | kernel and model | as L6 |
| R4 | A | Race: a failed prompt settles without writing the bash records held during its run | fixed: flush before settlement on successful appends, as in Pi | D5. The moved-file fixture covers write failure: LeanPi restores the unwritten suffix and settles, whereas Pi keeps the list and skips settlement. Model trace of the old behaviour: prompt, start, bash, record held, turn throws, fail, settled with the record held | trace: a record held during a run | `settleSkipsBash` | kernel and model | as L8 |
| R5 | B | Race: during the RPC `compact` command (`busy = false`), bash records and session commands append behind the compaction's snapshot | refuted: the compaction commits on the live session, after the appended records, and projection keeps them | D7; theorem `Session.projectEntries_split` (row T4) | model: the kernel returns a flush decision for a bash record during `compact`; trace: a record between `firstKeptEntryId` and the compaction | `fromCompactionOnly` | production function | `Session.append` (file IO); pinned commit path: RPC supplies `Runtime.appendEntry` (`RpcSession.lean:237`, pinned in 216–257), `compactSession` selects it (`InteractiveCompaction.lean:163`), and it reads, appends to and updates the live session under the mutex (`RpcSession.lean:59–64`) |
| R6 | A | Race: interactive compaction writes back a session read before summarization, losing a concurrent write | refuted: no other writer while the worker runs | D8. Every session command is refused while running (`Interactive.refusedWhileRunning`) | check: `/compact` is refused while running, `/help` is not | `busyCommands.erase` | production function | the terminal UI's key handling (cycle keys, menus), cited in D8 and not modelled |
| R8 | A | Race: a `compact` task whose `finally` runs late ends a newer `compact` command's compaction, so a prompt can start during it (found by the model) | fixed: generation-checked cleanup, a deliberate divergence from concurrent Pi commands | D17. A separate two-prompt, two-compact run checks exclusion (3919 states); theorem `Lifecycle.real_compactEnd_own`. No deterministic macOS replay: the window lies between a compact task's response and its `finally`. Model trace of the old behaviour: compact, its summarization ends, prompt, start, compact again (abort, the prompt settles, wait, begin), the first task's `finally`, prompt, start during the second compaction | model: a prompt starts while an earlier compact task has not run its `finally` | `staleCompactEnd` | kernel and model | as L2 |
| R7 | A | Race: a `clear_queue` between the end of a run's decision to continue and its drain starts a turn with no new message | fixed: confirmed (found by the model), then fixed as in Pi | D6; theorem `Lifecycle.real_continue_delivers`. No deterministic macOS replay: the window lies between two kernel steps of the prompt task. Model trace of the old behaviour: prompt, start, turn, follow-up queued, end, settle continues, clear, drain finds nothing, the next turn has no input | trace: the end of a run continues with a queued follow-up | `continueWhenEmpty` | kernel and model | as L5 |
| T1 | B | `closePending` is a pure function (the caller passes the time stamp); a trailing open tool-call batch is closed, and repeated tool-call ids in one message are excluded by a stated precondition | fixed: a trailing batch stayed open; now closed, as in Pi | D19 (trailing batch) and D21 (repeated ids). Defensive for directly supplied or prepared histories ending in open calls | trace: a history that ends with an unanswered call | `closeTrailing` | production function | distinct full and wire call ids within one reply (D21) |
| T2 | B | Pairing: in provider-visible history, every result answers an open call of the latest assistant message, and every call of a finished assistant message has exactly one result before the next other message; held system messages follow the results, and nothing but results and unfinished assistant messages is dropped | theorem: `Transcript.closePending_paired`, `Transcript.closePending_kept` | Over any history whose finished assistant messages have distinct call ids (D21). A result that answers no open call is dropped, unlike Pi (D20) | trace: a system message between a call and its result, a missing result, an unmatched result and an aborted reply | `keepUnmatched` | production function | D21 |
| T3 | B | A successful `Session.insert` keeps entry ids unique and non-empty, every parent before its children, and each id mapped to its entry, from a well-formed state | theorem: `Session.insert_wellFormed`, `Session.activeEntries_fuel` | Every session is built by `insert` from an empty one (`parse`, `load`, `fork`, `append`). Exact lookups and earlier parents bound the traversal: extra fuel gives the same branch; it agrees with the earlier `while` loop on the session fixture from every leaf (D22) | trace: a child of a present parent is accepted; an unknown parent and a repeated id are refused | `checkParent` | production function | `Json` parsing of the `id`, `parentId`, `type` and `timestamp` fields |
| T4 | B | Projection keeps the eligible active-branch suffix from `firstKeptEntryId`, in order, subject to context edits | theorem: `Session.projectEntries_split`, `Session.visibleEntries_split`, `Session.projectEntries_noAnchor` | When the anchor names an earlier entry on the active branch: the compaction, then the eligible entries from `firstKeptEntryId` up to it, then every later entry; `visibleEntries` drops the entries that a context edit among them removes. A self, missing or off-branch anchor keeps only the compaction and later entries before edits | trace: a self anchor and a kept range with an earlier compaction, a system message, a record appended during summarization, and a context edit | `keepIneligible` | production function | the conversion of each visible entry to a message (`projected`'s loop) |
| K1 | C | One lock client for auth.json, settings.json and trust.json (`Lock.lockStep`, configured by `LockConfig.auth` and `LockConfig.config`); with LeanPi's process calling it, the auth.json lock runs keep their verdicts | checker: `LeanPiSpec/AuthLock.lean` runs 2 and 3 | Instance: one locked operation per process; run 2 has LeanPi, Pi's startup reader and Pi's writer (100096 states), run 3 LeanPi and Pi's refresher (774782 states); no state constraints, no stall. 63-bit state fingerprints, collision bound in D13. Every other run keeps its verdict; the counts changed because LeanPi no longer takes a second stat of a lock that was not stale (D24). Thresholds (`LeanPiSpecSlow/AuthLockThreshold.lean`), with LeanPi, Pi's startup reader and Pi's writer: one process late by 8 ticks in total, every invariant holds (5487352 states); at 9, LeanPi's lock and data invariants fail, and freshness holds (7181163 states); at 10, freshness fails. The 8/9-tick bound of the earlier model does not move | model: LeanPi commits | `skipOwnershipCheck` | kernel and model | Pi's lock code (`auth-storage.js`, `proper-lockfile`), cited by line; the shell spans of `Auth.lean` and `OAuth.lean`, pinned by checksum |
| K2 | C | Disjoint successful updates of current-schema settings.json keys by Pi and LeanPi both survive, file present at the start | checker: `LeanPiSpec/ConfigLock.lean` | Instance: one write each by LeanPi and Pi, two `mkdir` attempts each (D25), no stall; no state constraints; 122 states. 63-bit state fingerprints, collision bound in D13 | model: both writers commit | `ignoreHeldLock` | kernel and model | Pi migrates legacy keys before merging (settings-manager.js:281–305, 449–454). Pi's writer and `lockSync` (D26); `Settings.lean`'s shell spans |
| K3 | C | Disjoint successful updates of settings.json by Pi and LeanPi both survive, file absent at the start | failing: Pi computes its first write before it locks, and loses LeanPi's update with no stall | D23. Passing variant: Pi locking first (`piLockFirst`, a switch of the Pi model, not LeanPi code): 122 states | model: both writers commit | `ignoreHeldLock` | kernel and model | as K2 |
| K4 | C | An unrelated trust.json write preserves the initial and LeanPi distrust values (`some false`) and Pi's entry, file present at the start | checker: `LeanPiSpec/ConfigLock.lean` | Instance: one write each, two `mkdir` attempts each (D25), no stall; no state constraints; 122 states. 63-bit state fingerprints, collision bound in D13 | model: both writers commit | `ignoreHeldLock` | kernel and model | Pi's trust writer and `lockSync` (D26), cited by line; `Settings.lean`'s shell spans |
| K5 | C | Pi preserves LeanPi’s stored `false` on an unrelated trust.json write, file absent at the start | checker: `LeanPiSpec/ConfigLock.lean` | Instance: as K4, with no file at the start; no state constraints; 122 states. 63-bit state fingerprints, collision bound in D13 | model: both writers commit | `ignoreHeldLock` | kernel and model | as K4 |
| K6 | C | Pi's first settings write, computed before it takes the lock, at zero stall | failing: confirmed; LeanPi's entry is lost | D23. Model trace: LeanPi locks; Pi finds no file; LeanPi reads, writes and releases; Pi computes from no file, locks and writes. Passing variant: `piLockFirst` | model: Pi overwrites LeanPi’s entry after observing an absent file | `ignoreHeldLock` | kernel and model | as K2 |
| K7 | C | Stall thresholds of the settings.json and trust.json locks | checker: `LeanPiSpec/ConfigLock.lean` | Instance: settings present, trust present and trust absent, one process stalls for at most 10 or 11 whole model ticks in total; no state constraints. At 10 ticks every property holds (7287 states each). At 11 a stale takeover can break LeanPi’s commit ownership and data preservation. 63-bit state fingerprints, collision bound in D13 | model: takeover at 11 ticks and probe writes that invalidate each saved mtime comparison | `ignoreHeldLock` | kernel and model | as K2. Each 20 ms retry costs zero ticks. An already-aged real lock can cross the stale cutoff during a retry (D25) |

## Lock-free flags

These flags stay outside the kernels (D11). Each write to one of them is its own action in
`LeanPiSpec/Lifecycle.lean`.

| Flag | Writers |
|---|---|
| `Runtime.cancelled` | reader: abort and `compact` set it, a prompt's start and `compact` clear it; prompt task: clears it when the end of a run continues |
| `Runtime.retrying` | prompt task: sets it for a retry wait and clears it after |
| `Runtime.retryAborted` | reader: abort and `abort_retry` set it; prompt task: clears it before a retry wait |

## Final audit

### Results by stage

- **A (run lifecycle).** Eight properties hold as theorems on production (L1–L5, L7, L8) or as a
  checker result (L9). L6, "continuations belong to their run", stays failing, as Pi has it.
  Five races were confirmed and fixed (R1, R2, R4, R7, R8), one is kept (R3) and one refuted (R6).
- **B (transcript and session tree).** Four properties hold as theorems (T2–T4) or as a fix with
  a theorem behind it (T1). The race about appends during `compact` is refuted (R5).
- **C (locks).** Credential, settings and project-trust updates use one lock client.
  `storeOAuth` can first create an empty `auth.json` before taking the lock, as before.
  The auth verdicts hold (K1). At zero stall, disjoint current-schema settings updates survive
  with an existing file (K2), and unrelated trust writes preserve stored distrust (K4, K5).
  Pi can overwrite LeanPi’s entry after observing an absent settings file (K3, K6).
  K7 holds through 10 whole model ticks and fails at 11. Real retries wait 20 ms and can cross
  the stale cutoff. K7 charges zero time for them. Config writes publish atomically in the model
  (D28).

### Wall times (sandbox, Linux aarch64, 8 cores)

From a clean clone of the stage C branch at `1e455b6`, with the Veil packages already built,
each check run on its own: `lake build LeanPi` 59 s; `sh scripts/fv-check.sh` 2 s (with `LeanPi`
built); `lake build LeanPiSpec` 969 s; `lake build LeanPiSpecSlow` 6,323 s, of which the
`AuthLockThreshold` module took 4,195 s. In the working tree, the spec files alone took about
5 min 45 s (`AuthLock`), 4 min (`Lifecycle`) and 45 s (`ConfigLock`).

Linux review rerun through `cb99d10`, using existing dependency and build caches:
`lake build LeanPi` 16.4 s, `lake build LeanPiSpec` 380.2 s and `lake build LeanPiSpecSlow`
2496.2 s. The fast and slow builds overlapped. Rebuilding the final sync-probe change took
48.4 s for `LeanPiSpec`. The source audit took 1.0 s and all five test modules typechecked.

### What stays trusted

- **Theorems.** Lean's kernel and the three standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), pinned per theorem in `LeanPi/Verified.lean`.
- **Checker results.** Veil's explicit-state checker, run interpreted, and its temporal checker,
  whose verdicts Veil proves correct in Lean. The 63-bit fingerprints have the collision bounds
  of D13. A checker result covers the stated instance only.
- **Binding.** Production changes kernel state only through `lifecycleStep .real` and
  `lockStep .real`, enforced by the constructor audit and `fv-check.sh`. The code between kernel
  calls (thread control flow, file system calls) is modelled by hand. `CITED_SPANS` pins it by
  checksum, so an edit fails the check until the model is re-read.
- **Pi.** Pi 1.5.2's code and `proper-lockfile` 4.1.2 are read and cited by line, and modelled by
  hand.
- **Environment.** `mkdir` is atomic. Modification times are kept to the millisecond. A tick is
  one second, and stalls are limited by the stated budgets. Provider call ids are distinct
  within one reply (D21), and the terminal UI's key handling refuses session changes while a
  request runs (R6).
- **Not checked here.** The macOS link and `tests/run.sh`, which the coordinator runs on each
  PR head.
