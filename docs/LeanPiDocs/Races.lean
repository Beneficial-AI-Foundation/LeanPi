import VersoManual
import LeanPi.Interactive
import LeanPi.Lifecycle
import LeanPi.LifecycleTheorems
import LeanPi.LifecycleTraces
import LeanPi.Session

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open LeanPi

#doc (Manual) "Candidate Races (R1–R8)" =>
%%%
tag := "races"
%%%

Eight candidate concurrency races (`R1`–`R8`) were examined in stages A and B (`FV-LEDGER.md`, `FV-DECISIONS.md`).
Six (`R1`–`R6`) came from code review, and two (`R7`, `R8`) were discovered by the Veil model in `LeanPiSpec/Lifecycle.lean`.
Five were confirmed and fixed (`R1`, `R2`, `R4`, `R7`, `R8`), two were refuted (`R5`, `R6`), and one (`R3`) was confirmed on the production kernel and kept to match Pi 1.5.2.

:::table +header (align := left)
*
  * Race
  * Found by
  * Summary
  * Outcome
  * Decision

*
  * *R1*
  * Review (confirmed by model)
  * After an RPC `abort`, the run continued with a follow-up queued before the abort.
  * *Fixed as in Pi.* LeanPi records the kernel abort before setting the external flag. If abort acquires the lifecycle mutex before settlement claims the follow-up, settlement leaves that follow-up queued ({name}`Lifecycle.real_abort_stops_run`, `LeanPiSpec/Lifecycle.lean` `7,354` states and combined `10,461,506` states, `tests/rpc.py`).
  * `D2`

*
  * *R2*
  * Review (confirmed by model)
  * A failed prompt's settlement landed after the next prompt was acknowledged.
  * *Fixed in LeanPi.* Pi prevents the same interleaving when no extension handles `agent_settled`. In LeanPi, a failing prompt clears `busy` and emits settlement in one kernel step under the lifecycle mutex ({name}`Lifecycle.real_settled_once`, `LeanPiSpec/Lifecycle.lean` `42` states and combined `10,461,506` states). No deterministic macOS replay.
  * `D3`

*
  * *R3*
  * Review (confirmed by model)
  * An error escaping the agent call leaves a message queued during its run, with a settlement reported as `aborted = false`.
  * *Kept as in Pi (pinned failing on the production kernel).* Matches Pi's escaping-error `finally` path. `LeanPiSpec/Lifecycle.lean` pins a `continuations` violation and a passing `failReportsQueued := true` run in `175` states. `LeanPi/LifecycleTraces.lean` pins concrete failing kernel traces under `Variant.real`. The theorem for the passing variant is {name}`Lifecycle.reportsQueued_continuations`.
  * `D4`

*
  * *R4*
  * Review (confirmed by model)
  * A failed prompt settled without writing bash records held during its run.
  * *Fixed as in Pi on successful appends.* Held records flush before settlement under the lifecycle mutex ({name}`Lifecycle.real_settled_after_flush`, `LeanPiSpec/Lifecycle.lean` `50` states and combined `10,461,506` states). On append failure, LeanPi restores the unwritten suffix and still settles. The moved-file fixture in `tests/rpc.py` checks LeanPi's settlement and later recovery of held records. D5 cites the Pi source that retains the whole list and skips settlement.
  * `D5`

*
  * *R5*
  * Review
  * During RPC `compact` (`busy = false`), bash records and session commands append behind the compaction snapshot.
  * *Refuted.* Compaction commits on the live session through `Runtime.appendEntry` (`LeanPi/RpcSession.lean:59-64,237`, `LeanPi/InteractiveCompaction.lean:163`), after the appended records. Here `firstKeptEntryId` names an earlier entry on the active branch. {name}`Session.projectEntries_split` proves that projection keeps eligible entries from that anchor up to the compaction.
  * `D7`

*
  * *R6*
  * Review
  * Interactive compaction writes back a session read before summarization, losing a concurrent write.
  * *Refuted.* No other writer runs while the worker runs: {name}`Interactive.refusedWhileRunning` blocks all 10 session-changing commands while running (`LeanPi/Verified.lean`), cycle keys check `!state.running`, menus open only from commands, and interactive prompt and manual compaction take kernel admission (`LeanPi/InteractiveProvider.lean:68-70,243-253`).
  * `D8`

*
  * *R7*
  * Model (`LeanPiSpec/Lifecycle.lean`)
  * A `clear_queue` between the end of a run's decision to continue and its drain started a turn with no new message.
  * *Fixed as in Pi.* Continuation now drains the next queued messages in the same kernel `.settle` step ({name}`Lifecycle.real_continue_delivers`, `LeanPiSpec/Lifecycle.lean` `326` states and combined `10,461,506` states). No deterministic macOS replay.
  * `D6`

*
  * *R8*
  * Model (`LeanPiSpec/Lifecycle.lean`)
  * A `compact` task whose `finally` ran late ended a newer `compact` command's compaction, allowing a prompt to start during it.
  * *Fixed (deliberate divergence from concurrent Pi commands).* Each compaction receives a generation number (`compactGen`), and `.compactEnd` clears compaction flags only for the latest generation ({name}`Lifecycle.real_compactEnd_own`, `LeanPiSpec/Lifecycle.lean` two-prompt, two-compact run `3,919` states, {name}`Lifecycle.Traces.staleEnd`). No deterministic macOS replay.
  * `D17`
:::

# Notes on Behaviour Differences and Replays

Four points distinguish how these races behave in LeanPi versus Pi 1.5.2 and how they are tested:

* *R1 split-abort schedule (`D2`).*
  Before the final serialization fix, setting `Runtime.cancelled` outside the lifecycle mutex before recording the kernel abort still let a settlement that observed cancellation claim a queued follow-up ({name}`Lifecycle.Traces.lateAbortRecord`).
  LeanPi now records the kernel abort before setting the external flag under the same mutex. If abort acquires the mutex before settlement claims the follow-up, settlement leaves it queued.
  Inside an active turn (`LeanPi/Agent.lean:220-227`), cancellation is still read before separate steering and follow-up drains, so a reader abort between those steps can precede a queued message emission.

* *R4 append failure (`D5`).*
  When flushing held bash records succeeds, LeanPi and Pi both flush before settlement.
  When appending a held record fails, Pi throws from `appendMessage` without clearing `_pendingBashMessages` and skips settlement, while LeanPi restores the unwritten suffix and still settles.

* *R8 concurrent compactions (`D17`).*
  Pi uses one shared `_compactionAbortController` field cleared by each task's `finally`.
  LeanPi keeps generation-checked cleanup as a deliberate divergence for overlapping RPC `compact` commands.
  Once the inner compaction starts, admission can release before `compaction_end` and the RPC response (`FV-DECISIONS.md:267-274`).
  A failure before the inner operation starts sends the error response first and releases admission in the outer `finally` (`LeanPi/Rpc.lean:278-284`).
  L2 covers exclusion through release.

* *Deterministic macOS replays (`R2`, `R7`, `R8`).*
  Three fixed races (`R2`, `R7`, `R8`) have no deterministic macOS replay in `tests/rpc.py`, because each window lies between two statements or kernel steps of an asynchronous task (`FV-LEDGER.md:42,47,48`).
  For every fixed race, `LeanPi/LifecycleTraces.lean` checks explicit kernel event sequences. `LeanPiSpec/Lifecycle.lean` pins the old variant's violation diagnostic and the number of states the passing run explores under {name}`Lifecycle.Variant.real`.

Separate from `R1`–`R8`, the Veil lock models in stage C and phase 1 also pin two zero-stall failures. In auth Run 1 (`LeanPiSpec/AuthLock.lean`), Pi's startup reader removes the refresher's lock after 11 seconds, before its 15-second update. In `K3` and `K6` (`LeanPiSpec/ConfigLock.lean`, `D23`), Pi computes an update for an initially absent `settings.json` before locking and can later overwrite LeanPi's entry.
Both are described in {ref "areas"}[Verification by Area].
