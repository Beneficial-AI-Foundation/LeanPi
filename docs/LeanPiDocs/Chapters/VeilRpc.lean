import Verso
import VersoManual
import VersoBlueprint
import LeanPiDocs.Code
import LeanPiDocs.Diagrams

open Verso.Genre
open Verso.Genre.Manual
open Informal
open LeanPiDocs

#doc (Manual) "What Veil is, which parts LeanPi uses, and the RPC thread races" =>

The theorems in Chapter 5 hold for event sequences of arbitrary length that satisfy their hypotheses on `lifecycleStep .real`, yet they do not check whether the concurrent threads in `Rpc.lean`, `RpcSession.lean`, and `Agent.lean` acquire the lifecycle mutex in the right order, coordinate with lock-free flags, or eventually settle every started prompt.
To check those multi-thread interleavings, LeanPi uses Veil.

:::group "lifecycle_veil"
The Veil introduction (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Smoke.lean`) and the finite-state Veil model of the RPC threads around `lifecycleStep` (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean`).
:::

# What Veil is and which parts LeanPi uses

As Chapter 1 explains, LeanPi uses Veil (`verse-lab/veil`, pinned to `v4.35.0` at `00a1f980bd46bf3f039d355db141183d05797e9f`) so concurrent thread and lock models can call LeanPi's production step functions directly inside Lean (D1).
The model files under `SRC/LEAN/SPEC/LeanPiSpec/` use three Veil features:

1. *Finite explicit-state safety search (`#model_check interpreted`).*
   Veil explores all reachable states within fixed instance bounds, checks `safety` and `invariant` predicates, checks `termination` deadlock rules, and reports violations on reachability canaries and mutant variants.
   LeanPi runs `#model_check` in `interpreted` mode so ordinary non-`module` LeanPi kernels (`LeanPi.Lifecycle`, `LeanPi.Lock`) can be imported without bringing Veil into the `leanpi` binary, and because a compiled checker would link the package's C shims (`curl`, `libyaml`, D1).
   `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean`, `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean`, and `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockTen.lean` also set `set_option veil.deferVCGeneration true` because they do not run SMT verification conditions.
2. *Finite temporal liveness checking (`#temporal_check`).*
   Veil checks linear temporal logic properties with weak fairness (`𝒲ℱ`) over the finite product graph of system states and Büchi automaton states, used for eventual RPC prompt settlement (L9).
3. *SMT-backed inductive invariants (`#check_invariants`).*
   With `set_option veil.smt.trust false` (enforced by `SRC/LEAN/PROOF/LeanPiProofs/Audit/CheckSmtTrust.lean`, which also rejects weakening `veil.synthesizer.trust` or `veil.violationIsError`, D15, D37), Veil sends per-action verification conditions to `cvc5` and replays each solver answer as a Lean kernel proof.
   On `main`, `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Smoke.lean` exercises `#check_invariants` as a setup check, `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockAll.lean` proves 374 conditions for `settings.json` and `trust.json` locks (K9), and `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLockAll.lean` proves 1,023 action conditions for `auth.json` locks (K10).

Outside Veil, {LeanPiDocs.sourceLink "tla/ConfigLock.tla"}[tla/ConfigLock.tla] and {LeanPiDocs.sourceLink "scripts/tlc-check.sh"}[scripts/tlc-check.sh] independently cross-check the 31 finite settings and trust runs in TLC (Chapter 7, D40).

## Reading a Veil module: the `Smoke` setup check

`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Smoke.lean` is a two-action mutex that demonstrates Veil's DSL and runs both `#model_check interpreted` (on `Fin 2`) and `#check_invariants` (with `veil.smt.trust false` over an arbitrary `process` type: six invariant goals plus three nonthrowing goals) on every `lake build LeanPiSpec`.

In Veil's `safety` and `invariant` clauses, unbound uppercase names (`P`, `Q`) are implicitly universally quantified over the carrier type (`∀ P Q : process`), while action parameters (`p : process`) are bound explicitly in lowercase.

::::definition "veil_smoke" (parent := "lifecycle_veil")
:::LeanPiDocs.rangePair "veil module Smoke" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Smoke.lean") (startLine := 20) (endLine := 58) (hash := "8dcefe1de75fbab7")
A `veil module` declares uninterpreted carrier types (`type process`), mutable state (`individual locked`, `relation critical`), an initial state (`after_init`), guarded atomic transitions (`action enter`, `action leave`), target `safety` clauses (`mutex`), and strengthening `invariant` clauses (`locked_if_critical`).
`#gen_state` and `#gen_spec` synthesize the relational transition system, `#model_check interpreted` searches all reachable states of the `Fin 2` instance, and `#check_invariants` proves inductiveness for any number of processes with `cvc5` answers replayed inside Lean's kernel.
:::
::::

# The RPC thread model around `lifecycleStep`

For the run lifecycle, bugs arise from interleavings across 42 actions, three lock-free runtime flags (`Runtime.cancelled`, `Runtime.retrying`, `Runtime.retryAborted`, D11), and liveness (L9).
`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean` imports `CODE.LeanPi.Lifecycle` directly so every action that updates kernel state after initialization calls `LeanPi.Lifecycle.lifecycleStep` (D1).
The hand-written part of `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean` is the thread control flow between kernel calls, whose cited spans in `Rpc.lean`, `RpcSession.lean`, and `Agent.lean` are checksum-pinned in `scripts/fv-check.sh` (`CITED_SPANS`).

The reader (`RPC`), active prompt worker (`WPC`), and latest `compact` task (`CPC`) each have a program-counter enum; displaced `compact` tasks sit in `staleTasks`, and outstanding `bash` tasks are tracked by the counter `running`.
The shared mutex `holder` is one of `nobody`, `reader`, `worker`, or `basher`.

::::definition "veil_lifecycle_state" (parent := "lifecycle_veil") (uses := "lifecycle_state")
:::LeanPiDocs.rangePair "Lifecycle enums" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean") (startLine := 129) (endLine := 149) (hash := "19beaa5171f51b1c")
The Veil module `Lifecycle` declares enums for the single-command reader (`RPC`), the active prompt task (`WPC`), manual compaction tasks (`CPC`), provider outcomes (`final`, `tools`, `fails`, `throws`), mutex ownership (`owner`), and active task kind (`task`).
:::
:::LeanPiDocs.rangePair "Lifecycle thread state" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean") (startLine := 178) (endLine := 191) (hash := "94d7798ed5c56d80")
State variables hold those program counters (`rpc`, `wpc`, `cpc`), the background shell counter `running`, displaced compaction tasks in `staleTasks`, and failed-prompt tails (`tail`).
:::
::::

::::definition "veil_kernel_binding" (parent := "lifecycle_veil") (uses := "veil_lifecycle_state, lifecycle_step")
:::LeanPiDocs.rangePair "k, holder, flags" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean") (startLine := 172) (endLine := 176) (hash := "f2d0eee7af395350")
The Veil state embeds the production `LifecycleState Nat Nat` directly as `k`, instantiating messages and bash records as `Nat` because `lifecycleStep` is polymorphic in `α` and `β` and never inspects their payloads.
Alongside `k` and the mutex `holder`, the state tracks the three lock-free runtime flags (`rtCancelled`, `retrying`, `retryAborted`).
:::
::::

Every action that updates `k` after initialization calls `LeanPi.Lifecycle.lifecycleStep variant k ...` and stores `r.1` back into `k` (read-only checks such as `PromptLock` and `Turn` read `k.compacting` or `k.cancelled` directly).
Each write to one of the three lock-free flags is its own action, exploring interleavings within the bounded instance.
Inside `After` (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean:619-632`), the cancellation poll and steering drain run in one action, leaving the in-turn window of D2 outside this model.

:::LeanPiDocs.rangeCard "action After" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean") (startLine := 619) (endLine := 632) (hash := "1c4dfed939dc96f0")
:::

Two further actions show how the Veil threads call `lifecycleStep` and record ghost observations.

::::definition "veil_action_start" (parent := "lifecycle_veil") (uses := "veil_kernel_binding")
:::LeanPiDocs.rangePair "action Start" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean") (startLine := 340) (endLine := 362) (hash := "0cf3eda561964d79")
In `Start`, the reader calls `lifecycleStep variant k .start` while holding the lifecycle mutex.
If the effect is `.started`, it checks whether an earlier prompt is still unsettled (`orderBroken`) or a manual compaction is live (`overlapped`), starts the worker task at `WBegin`, and releases `holder`.
:::
::::

::::definition "veil_action_settle" (parent := "lifecycle_veil") (uses := "veil_kernel_binding")
:::LeanPiDocs.rangePair "action Settle" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean") (startLine := 690) (endLine := 717) (hash := "8e53adc95df21c28")
In `Settle`, the worker acquires `holder`, calls `lifecycleStep variant k (.settle false aborted .oneAtATime .oneAtATime)`, and branches on the returned effect: move to `WSettle2` if held bash records were flushed, call `EmitSettled` and return to `WOff` if settled, or move to `WCont` if continuing (setting `workAfterAbort` if the run was aborted).
:::
::::

# Race checks and how the model caught R7 and R8

`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean:846-988` checks the six modelled RPC races: five pre-fix `Variant` switches (expected to fail) paired with `Variant.real` (expected to pass), plus R3 where `Variant.real` fails and the alternative `failReportsQueued := true` passes:

- *R1 (`abortContinues := true` fails `abort_stops_run`; `Variant.real` passes in 7,354 states).*
  Recording kernel abort before setting `Runtime.cancelled` under the mutex stops settlement from claiming a queued follow-up.
- *R2 (`splitFail := true` fails `settlement_order`; `Variant.real` passes in 42 states).*
  Emitting `agent_settled` inside the mutex step that clears `busy` prevents a second prompt from being acknowledged before the first settlement lands.
- *R3 (`Variant.real` fails `continuations`; `failReportsQueued := true` passes in 175 states).*
  When an error escapes the agent call to the session while a follow-up is queued and no abort arrived, and flushes and settlement output succeed, both Pi 1.5.2 and LeanPi settle with `aborted = false` and leave the follow-up queued.
- *R4 (`failKeepsBash := true` fails `bash_flushed`; `Variant.real` passes in 50 states).*
  Flushing held bash records on the error exit closes that window when session appends succeed. If an append fails, Pi retains the list and skips settlement, whereas LeanPi restores the unwritten suffix and settles.
- *R7 (`separateDrain := true` fails `no_empty_turn`; `Variant.real` passes in 326 states).*
  Found by the Veil model: a `clear_queue` command landing between the continuation decision and a separate drain started an empty next turn. Claiming the queued messages inside `.settle` closed it.
- *R8 (`staleCompactEnd := true` fails `exclusion`; `Variant.real` passes in 3,919 states).*
  Found by the Veil model: a displaced compact task's late outer `finally` cleared a newer compaction's admission and allowed a prompt to start during compaction.

:::LeanPiDocs.r8SequenceDiagram
:::

# Safety invariants, eventual settlement (L9), and bounds

Each safety property in `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean` asserts that a ghost violation flag stays `false` (gated by a boolean switch so individual runs can isolate one property or disable `continuations`).
The predicate `termination [quiet]` tells Veil that a state with no enabled outgoing action is allowed only when every thread is idle, no mutex is held, and no stale compaction or pending failure tail remains.

::::theorem "veil_properties_l9" (parent := "lifecycle_veil") (uses := "veil_action_start, veil_action_settle, thm_exclusion, thm_abort, thm_settled_once")
:::LeanPiDocs.rangePair "safety, settles, quiet" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean") (startLine := 808) (endLine := 839) (hash := "fc8771e0d7c1ea8c")
Under weak fairness (`𝒲ℱ`) on the 35 internal progress actions (every action except the 7 reader command arrivals), the temporal property `settles` (row L9) states that whenever `unsettled > 0` holds, `unsettled = 0` eventually holds:
$$`\square\,(\textsf{unsettled} > 0 \;\to\; \lozenge\,(\textsf{unsettled} = 0)).`
Together with the seven `safety` flags and the deadlock predicate `quiet`, these properties are checked by `#model_check` and `#temporal_check` on finite bounded instances of `Variant.real`.
:::
::::

::::theorem "veil_instance_runs" (parent := "lifecycle_veil") (uses := "veil_properties_l9")
:::LeanPiDocs.rangePair "#temporal_check & #model_check" (path := "SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean") (startLine := 1085) (endLine := 1130) (hash := "25aa287d46fd6cc7")
Under the instance bounds pinned in `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean` with `variant := Variant.real`:

- *Combined safety run (10,461,506 states).* With `maxPrompts := 2`, `maxQueued := 1`, `maxTurns := 1`, `maxBash := 1`, `maxCompacts := 1`, and `abort`, `clear_queue`, provider throw, and one retry enabled, six safety invariants hold with no violation: `settlement_order`, `abort_stops_run`, `bash_flushed`, `no_empty_turn`, `exclusion`, and `retry_cancelled`. (`checkQueued` is `false` because `continuations` fails on production.)
- *Eventual settlement (L9, two `#temporal_check` runs).* Run 1 checks `settles` over 60,318 product states (`maxPrompts := 2`, `maxQueued := 1`, with abort, throw, and retry). Run 2 checks `settles` over 87,993 product states (`maxPrompts := 1`, `maxQueued := 1`, `maxTurns := 1`, `maxBash := 1`, `maxCompacts := 1`, with `clear_queue`). Both report no liveness violation. Turning on the mutant `continueWhenEmpty := true` violates `settles`.
:::
::::

Seven reachability canaries (`canary_settles` through `canary_retry_cancel`) must each fail their negative invariant, witnessing two settlements, continuations, held bash records, aborted runs, bash writes during compaction, stale compaction tasks, and cancelled retries (the `continuations` failure condition is witnessed directly by the failing R3 run).

# What a passing check covers and what it omits

A passing `#model_check` safety run explores every interleaving *within the stated finite budgets*, up to hash collisions in Veil's 63-bit state fingerprints.
If the fingerprint hash behaves uniformly, storing $`n` states has collision probability at most $`n(n-1)/2^{64}`: below $`6.0 \times 10^{-6}` for the 10,461,506-state combined run and below $`10^{-7}` for the smaller safety runs (D13).
Because a collision could hide an unexplored state and budgets are finite, `#model_check` does not prove safety for arbitrary workloads.

The two L9 `#temporal_check` runs use a separate checker (`Veil.LivenessMC.checkAllWithProgress`, backed by `Lasso`), storing product states directly in a map and set (60,318 and 87,993 product states) without 63-bit fingerprinting.
They rely on the environment assumptions in D14: incoming commands stop, every run does finite work (bounded tool-call replies and at most one retry), the model provider always returns (its call is weakly fair), and threads are scheduled fairly.

Several runtime features stay outside `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean` (D14): more than one retry per run, retry backoff delays, threshold and overflow compaction inside a run, `Terminal.interrupted`, `QueueMode.all` (the model keeps `oneAtATime`), session switching and reset, output-channel write errors, session-file write failures other than a prompt-task throw, extension commands, and interactive terminal UI key handling.
