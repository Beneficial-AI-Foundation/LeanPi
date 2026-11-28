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

## Rows

| Row | Stage | Property | Verdict | Evidence | Canary | Mutant | Binding | Trusted |
|---|---|---|---|---|---|---|---|---|
| L1 | A | Single flight: a second `Agent.runMessages` or RPC start is refused while a run is active | theorem: `Lifecycle.real_runBegin_single`, `Lifecycle.real_start_single` | Step lemmas over `lifecycleStep .real`; axioms pinned in `LeanPi/Verified.lean` | trace: `runBegin` twice and `start` twice are refused | `runIgnoresRunning` | kernel | `Std.Mutex` exclusion; the caller acts on the effect |
| L2 | A | No prompt runs during the RPC `compact` command | theorem: `Lifecycle.real_exclusion` | Invariant of every reachable kernel state. The model checks the same property on its threads (`exclusion`, on ghost task state), which found row R8 | trace: `start` during `compact`, and `compact` during a run, are refused | `compactIgnoresBusy` | kernel | `Std.Mutex` exclusion; the reader handles one command at a time |
| L3 | A | RPC abort: an abort during a run stops it before another turn, settles it as aborted and keeps the queued messages | theorem: `Lifecycle.real_abort_stops_run` | Step lemmas; the abort is recorded in the kernel and cleared only by the next start | trace: an abort during a run with a follow-up queued | `abortForgotten` | kernel | `Std.Mutex` exclusion; `Runtime.cancelled` is lock-free (D11) |
| L4 | A | Interactive interrupt: clearing the queues and aborting leaves both queues empty and the run cancelled | theorem: `Lifecycle.real_interrupt_clears` | The terminal UI calls `clearPending` and then `abort` (`Interactive.lean`) | trace: both queues cleared, then the abort | `clearKeepsFollowUp` | kernel | the terminal UI's call order (not modelled) |
| L5 | A | Queue conservation: every queued message is delivered once, still queued, or removed by a clear | theorem: `Lifecycle.real_conservation` | A permutation over any event sequence from any state | trace: queue, start, queue while busy, drain both queues, clear | `drainKeeps` | kernel | `Std.Mutex` exclusion |
| L6 | A | Continuations belong to their run: a settlement reported as not aborted leaves both queues empty | failing: a failed prompt settles as not aborted with messages queued, as in Pi | D4; passing variant `Lifecycle.reportsQueued`, theorem `Lifecycle.reportsQueued_continuations` | trace: the end of a run continues with a queued follow-up | `settleIgnoresQueue` | kernel | `Std.Mutex` exclusion |
| L7 | A | Settlement order: on a working output channel each acknowledged start owns exactly one settlement, emitted before the next start | theorem: `Lifecycle.real_settled_once` | Over any event sequence without `abandon` (a failed write of the acknowledgement) | trace: two prompts start and settle in turn | `startIgnoresBusy` | kernel | effects are emitted inside the step's critical section; the output channel works |
| L8 | A | Bash records: a record that completes during a run is held, and held records are written before the run's settlement | theorem: `Lifecycle.real_record_held`, `Lifecycle.real_settled_after_flush` | Holding is a step lemma; writing is an invariant of reachable states, except after a failed write (`fail` with `writeHeld = false`), when the records stay held | trace: a record held during a run, written, then the settlement | `recordIgnoresBusy` | kernel | the session file accepts the writes |
| L9 | A | Eventual settlement: with input stopped, finite work, a provider that returns and fairly scheduled threads, every acknowledged prompt settles | checker: two `#temporal_check` runs of `LeanPiSpec/Lifecycle.lean` | Instance: run 1 has two prompts, one queued message, abort, failures and one retry; run 2 has one prompt, one queued message, one reply with tool calls, one bash command, `clear_queue` and `compact`. No state constraints; budgets bound the instance. 77428 and 83681 product states. 63-bit state fingerprints, collision bound in D13. Assumptions in D14 | model: two prompts settle | `continueWhenEmpty` | kernel and model | the threads' control flow between kernel calls (cited spans); D14's assumptions |
| R1 | A | Race: after an RPC abort, the run continues with a follow-up queued before it | fixed: confirmed, then fixed as in Pi | D2. A run with every reader command, failures, a retry, tool calls and bash finds no violation of R1, R2, R4, R7, R8 or L2 on production (8721732 states; collision bound in D13). `tests/rpc.py` now checks that the follow-up stays queued. Model trace of the old behaviour: prompt, start, steer, abort flag, turn sees it, end, settle continues, clear flag, drain, kernel abort, next turn uncancelled | model: a run aborted while busy settles | `abortForgotten` | kernel and model | as L3 |
| R2 | A | Race: a failed prompt's settlement lands after the next prompt is acknowledged | fixed: confirmed, then fixed as in Pi | D3. No deterministic macOS replay: the window lies between two statements of the failing task. Model trace of the old behaviour: prompt, start, turn throws, fail clears busy, prompt, start, then the old settlement | trace: two prompts start and settle in turn | `startIgnoresBusy` | kernel and model | as L7 |
| R3 | A | Race: a failed prompt leaves a message queued during its run, with a settlement reported as not aborted | failing: confirmed on production and kept, as in Pi | D4. Model trace: follow-up queued, prompt, start, turn throws, fail, settled as not aborted | trace: the end of a run continues with a queued follow-up | `settleIgnoresQueue` | kernel and model | as L6 |
| R4 | A | Race: a failed prompt settles without writing the bash records held during its run | fixed: confirmed, then fixed as in Pi | D5. No deterministic macOS replay: the only failure the tests can cause is a moved session file, where the write fails too and the records stay held, as before. Model trace of the old behaviour: prompt, start, bash, record held, turn throws, fail, settled with the record held | trace: a record held during a run | `settleSkipsBash` | kernel and model | as L8 |
| R5 | B | Race: during the RPC `compact` command (`busy = false`), bash records and session commands append behind the compaction's snapshot | refuted: the compaction commits on the live session | D7; projection theorem of row T4 | model: a bash record is written during `compact` | `compactSession` committing to its snapshot | production function | `Session.append` (file IO) |
| R6 | A | Race: interactive compaction writes back a session read before summarization, losing a concurrent write | refuted: no other writer while the worker runs | D8. Every session command is refused while running (`Interactive.refusedWhileRunning`) | check: `/compact` is refused while running, `/help` is not | `busyCommands.erase` | production function | the terminal UI's key handling (cycle keys, menus), cited in D8 and not modelled |
| R8 | A | Race: a `compact` task whose `finally` runs late ends a newer `compact` command's compaction, so a prompt can start during it (found by the model) | fixed: confirmed (found by the model), then fixed as in Pi | D17; theorem `Lifecycle.real_compactEnd_own`. No deterministic macOS replay: the window lies between a compact task's response and its `finally`. Model trace of the old behaviour: compact, its summarization ends, prompt, start, compact again (abort, the prompt settles, wait, begin), the first task's `finally`, prompt, start during the second compaction | model: a prompt starts while an earlier compact task has not run its `finally` | `staleCompactEnd` | kernel and model | as L2 |
| R7 | A | Race: a `clear_queue` between the end of a run's decision to continue and its drain starts a turn with no new message | fixed: confirmed (found by the model), then fixed as in Pi | D6; theorem `Lifecycle.real_continue_delivers`. No deterministic macOS replay: the window lies between two kernel steps of the prompt task. Model trace of the old behaviour: prompt, start, turn, follow-up queued, end, settle continues, clear, drain finds nothing, the next turn has no input | trace: the end of a run continues with a queued follow-up | `continueWhenEmpty` | kernel and model | as L5 |
| T1 | B | `closePending` is a pure function; the inputs production passes it (a trailing open tool-call batch, repeated tool-call ids) are handled or excluded by a stated precondition | theorem | planned | planned | `closePendingKeepsUnmatched` | production function | planned |
| T2 | B | Pairing: in provider-visible history, each eligible tool call has exactly one result before the next assistant message, with held system messages after the results | theorem | planned | planned | `closePendingKeepsUnmatched` | production function | planned |
| T3 | B | A successful `Session.insert` keeps entry ids unique and every parent before its children, from a well-formed state | theorem | planned | planned | `insertSkipsParentCheck` | production function | planned |
| T4 | B | Projection keeps the eligible active-branch suffix from `firstKeptEntryId`, in order, subject to context edits | theorem | planned | planned | `projectKeepsFromCompaction` | production function | planned |
| K1 | C | One lock client (acquire, renew, release) for auth.json, settings.json and trust.json; the auth.json lock runs hold with LeanPi's actions calling it | checker | planned | planned | `skipOwnershipCheck` | kernel and model | planned |
| K2 | C | Disjoint successful updates of settings.json by Pi and LeanPi both survive, file present at the start | checker | planned | planned | `skipOwnershipCheck` | kernel and model | planned |
| K3 | C | Disjoint successful updates of settings.json by Pi and LeanPi both survive, file absent at the start | checker | planned | planned | `skipOwnershipCheck` | kernel and model | planned |
| K4 | C | An unrelated trust.json write keeps a recorded distrust, file present at the start | checker | planned | planned | `skipOwnershipCheck` | kernel and model | planned |
| K5 | C | An unrelated trust.json write keeps a recorded distrust, file absent at the start | checker | planned | planned | `skipOwnershipCheck` | kernel and model | planned |
| K6 | C | Pi's first settings write, computed before it takes the lock, at zero stall | checker | planned | planned | `skipOwnershipCheck` | kernel and model | planned |
| K7 | C | Stall thresholds of the settings and trust locks | checker | planned | planned | `skipOwnershipCheck` | kernel and model | planned |

## Lock-free flags

These flags stay outside the kernels (D11). Each write to one of them is its own action in
`LeanPiSpec/Lifecycle.lean`.

| Flag | Writers |
|---|---|
| `Runtime.cancelled` | reader: abort and `compact` set it, a prompt's start and `compact` clear it; prompt task: clears it when the end of a run continues |
| `Runtime.retrying` | prompt task: sets it for a retry wait and clears it after |
| `Runtime.retryAborted` | reader: abort and `abort_retry` set it; prompt task: clears it before a retry wait |
