import Veil
import CODE.LeanPi.Lifecycle

/-!
# The RPC run lifecycle, as threads that share the kernel

RPC mode runs a reader thread that handles commands one at a time, one task for the active prompt
(or for a `compact` command), and one task per `bash` command. They share the lifecycle kernel
(`SRC/LEAN/CODE/LeanPi/Lifecycle.lean`), the `lifecycle` mutex and a few flags. This model gives each thread its
own program counter and calls the kernel's `lifecycleStep` for every critical section of the
kernel mutex, so the model and the runtime run the same decisions. What the model writes by hand is
the control flow of the threads between those calls (`Rpc.lean`, `RpcSession.lean`), cited on each
action.

The file imports the kernel directly. Lean 4.35 lets a non-`module` file import both Veil and the
non-`module` LeanPi modules, which is why this file has no `module` header. Model checking runs
interpreted: a compiled checker needs the module system and links the package's C library.

## Model

- **Kernel mutex.** Each call of `lifecycleStep` is one action, so kernel events interleave as
  they do at run time. An action may also emit what the runtime emits inside that critical
  section.
- **Lifecycle mutex.** `holder` is the thread that holds it. A prompt, a bash record and the end
  of a run hold it as in `Rpc.lean` and `RpcSession.lean`.
- **Lock-free flags.** `rtCancelled`, `retrying` and `retryAborted` are `Runtime.cancelled`,
  `Runtime.retrying` and `Runtime.retryAborted`; each write to one of them is its own action.
- **Reader commands.** `prompt` (with or without `streamingBehavior`), `steer`, `follow_up`,
  `abort`, `abort_retry`, `clear_queue`, `compact` and `bash`, each within a budget.
- **Tasks.** `jobs.active` holds the latest prompt or compact task, and `jobs.stop` waits for
  it. A compact task that a prompt task replaced in `jobs.active` keeps running until its
  `finally`.
- **Provider.** Each turn of the prompt task is one provider call. It returns a final reply, a
  reply with tool calls or a retryable error. A throw stands for an exception that escapes
  the turn, including its error handling. A cancelled call returns at once. Replies with tool calls and retries are limited by budgets, so every run has
  finite work.
- **Output.** Ghost state records the order of `started` acknowledgements and settlements.

## Code followed

The actions follow these spans, which `scripts/fv-check.sh` pins by checksum (`CITED_SPANS`):

- `SRC/LEAN/CODE/LeanPi/Rpc.lean:35-39` (`Jobs.stop`): `AbortWait`.
- `SRC/LEAN/CODE/LeanPi/Rpc.lean:52-72` (`startPrompt`): `Preflight`, `Start`, and the start of `Fail`.
- `SRC/LEAN/CODE/LeanPi/Rpc.lean:106-135` (`prompt`, `steer`, `follow_up`): `PromptLock`, `PromptEvent`, `Enqueue`.
- `SRC/LEAN/CODE/LeanPi/Rpc.lean:200-202` (`abort_retry`): `AbortRetry`, `AbortRetryWrite`.
- `SRC/LEAN/CODE/LeanPi/Rpc.lean:272-304` (`compact`, `bash`): `Compact`, `CompactClear`, `CompactBegin`, `CompactRespond`, `CompactDone`,
  `StaleEnd`, `Bash`.
- `SRC/LEAN/CODE/LeanPi/RpcSession.lean:71-81` (`appendHeld`, `recordBash`): `Record`.
- `SRC/LEAN/CODE/LeanPi/RpcSession.lean:87-104` (`logPromptError`, `failRun`): `Fail`, `Fail2`.
- `SRC/LEAN/CODE/LeanPi/RpcSession.lean:134-138` (`Runtime.abort`): `RequestAbort`, `AbortFlag`, `AbortRetryFlag`.
- `SRC/LEAN/CODE/LeanPi/RpcSession.lean:178-190` (`waitRetry`): `Retry1`, `Retry2`, `RetryWait`, `RetryDone`.
- `SRC/LEAN/CODE/LeanPi/RpcSession.lean:216-257` (`Runtime.compact`): `CompactRun`, `CompactEnd`, `CompactNotify`, `CompactInnerFinally`.
- `SRC/LEAN/CODE/LeanPi/RpcSession.lean:269-377` (`Runtime.submit`, `submitLoop`): `Begin` to `ContDrain`, `End`'s retry decision.
- `SRC/LEAN/CODE/LeanPi/Agent.lean:171-234` (`runMessages`): `Begin`, `Drain0`, `Turn`, `After`, `Follow`, `End`.

`Fail` with `splitFail`, `Tail`, `ContDrain` with `separateDrain` and `StaleEnd` with
`staleCompactEnd` follow the code before the fixes recorded in `FV-DECISIONS.md` (D3, D6, D17).

## Not modelled

- More than one retry per run, the retry's delay, overflow and threshold compaction inside a
  run, and `Terminal.interrupted`.
- Failures to write the output channel or the session file (except the failure of a prompt task).
- Queue modes stay one-at-a-time. Session switching, reset, and changes to automatic retry or
  compaction settings are outside the command budgets.
- Extension commands and preflight failures; `get_state`, which only reads.

## Properties

Each is a ghost flag that an action sets when it emits or does something the property forbids.
-/

open LeanPi.Lifecycle

namespace LifecycleModel

/-- The kernel's effects that the threads branch on. -/
def isStarted : Effect Nat Nat → Bool
  | .started => true
  | _ => false

def isQueuedOrRejected : Effect Nat Nat → Bool
  | .queued | .rejectedBusy | .rejectedCompacting => true
  | _ => false

def flushed : Effect Nat Nat → Bool
  | .flush _ _ => true
  | _ => false

def isSettled : Effect Nat Nat → Bool
  | .settled _ => true
  | _ => false

def settledAborted : Effect Nat Nat → Bool
  | .settled a => a
  | _ => false

def isContinue : Effect Nat Nat → Bool
  | .continue _ _ _ => true
  | _ => false

def continueMessages : Effect Nat Nat → List Nat
  | .continue ms _ _ => ms
  | _ => []

def compactionGen : Effect Nat Nat → Nat
  | .compactionBegan g => g
  | _ => 0

def continueSteering : Effect Nat Nat → Bool
  | .continue _ _ st => st
  | _ => false

def delivered : Effect Nat Nat → List Nat
  | .delivered ms => ms
  | _ => []

end LifecycleModel

open LifecycleModel

veil module Lifecycle

set_option maxRecDepth 4000
-- Model checking needs no verification conditions.
set_option veil.deferVCGeneration true

/- The threads that can hold the lifecycle mutex. -/
enum owner = {nobody, reader, worker, basher}

/- The reader thread. -/
enum RPC = {RIdle, RPrompt, RPreflight, RStart, RAbortFlag, RAbortRetryFlag, RAbortKernel, RAbortWait,
  RCompactClear, RCompactBegin, RAbortRetryWrite}

/- The task of the active prompt. -/
enum WPC = {WOff, WBegin, WDrain0, WTurn, WAfter, WFollow, WEnd, WSettle, WSettle2, WCont,
  WContDrain, WFail, WFail2, WRetry1, WRetry2, WRetryWait, WRetryDone}

/- The task of the latest `compact` command: before `Runtime.compact` marks compaction, while it
summarizes, and after it ends, before the task's own `finally`. -/
enum CPC = {CIdle, CRun, CEnd, CNotify, CInnerFinally, CRespond, CTail}

/- The task that `jobs.active` holds, which `jobs.stop` waits for. -/
enum task = {noTask, promptTask, compactTask}

/- A provider call returns a final reply, a reply with tool calls, a reply with a retryable
error, or throws. -/
enum outcome = {final, tools, fails, throws}

immutable individual variant : LeanPi.Lifecycle.Variant
-- Budgets.
immutable individual maxPrompts : Nat
immutable individual maxQueued : Nat
immutable individual maxTurns : Nat
immutable individual maxBash : Nat
immutable individual withAbort : Bool
immutable individual withClear : Bool
immutable individual maxCompacts : Nat
immutable individual withThrow : Bool
immutable individual withRetry : Bool
-- Property groups and canaries.
immutable individual checkOrder : Bool
immutable individual checkAbort : Bool
immutable individual checkQueued : Bool
immutable individual checkBash : Bool
immutable individual checkEmpty : Bool
immutable individual checkExclusion : Bool
immutable individual checkRetry : Bool
immutable individual canary : Nat

individual k : LeanPi.Lifecycle.LifecycleState Nat Nat
individual holder : owner
individual rtCancelled : Bool
individual retrying : Bool
individual retryAborted : Bool

individual rpc : RPC
individual wpc : WPC
-- Failed prompt tasks that still have to emit their settlements (split error exit).
individual tail : Nat
-- Bash commands started and not yet recorded.
individual running : Nat
individual active : task
-- The latest compact task: its state, the number its `compact` command began as, and the number
-- that `Runtime.compact` began as.
individual cpc : CPC
individual cgen : Nat
individual cgen2 : Nat
-- Displaced compact tasks retain both generation numbers and their remaining completion steps.
individual staleTasks : List (Nat × Nat × CPC)
-- The reader is stopping the active task for a `compact` command.
individual forCompact : Bool

-- The prompt the reader is handling: its message and `streamingBehavior`.
individual promptMsg : Nat
individual promptBehavior : Option Bool

-- The prompt task: replies with tool calls so far, whether the run was aborted, whether the next
-- call has new input.
individual turns : Nat
individual wasAborted : Bool
individual fresh : Bool
individual toolsPending : Bool
-- The next run starts with steering messages that the end of the previous run took.
individual steered : Bool
-- The last reply was a retryable error; retries used; whether the retry wait resumed.
individual failedReply : Bool
individual retries : Nat
individual resumed : Bool

-- Budgets used.
individual prompts : Nat
individual queued : Nat
individual bashes : Nat
individual aborts : Nat
individual clears : Nat
individual compacts : Nat
individual abortRetries : Nat

-- Ghost observations.
individual unsettled : Nat
individual orderBroken : Bool
individual abortedRun : Bool
individual workAfterAbort : Bool
individual settledQueued : Bool
individual settledHolding : Bool
individual emptyTurn : Bool
individual continued : Bool
individual settlements : Nat
individual heldRecord : Bool
individual wroteDuringCompaction : Bool
-- A `compact` command is between its start and the end of its summarization.
individual compactLive : Bool
individual overlapped : Bool
individual retryCancelled : Bool
individual retryAfterCancel : Bool

#gen_state

after_init {
  k := LeanPi.Lifecycle.LifecycleState.init
  holder := nobody
  rtCancelled := false
  retrying := false
  retryAborted := false
  rpc := RIdle
  wpc := WOff
  tail := 0
  running := 0
  active := noTask
  cpc := CIdle
  cgen := 0
  cgen2 := 0
  staleTasks := []
  forCompact := false
  promptMsg := 0
  promptBehavior := none
  turns := 0
  wasAborted := false
  fresh := false
  toolsPending := false
  steered := false
  failedReply := false
  retries := 0
  resumed := false
  prompts := 0
  queued := 0
  bashes := 0
  aborts := 0
  clears := 0
  compacts := 0
  abortRetries := 0
  unsettled := 0
  orderBroken := false
  abortedRun := false
  workAfterAbort := false
  settledQueued := false
  settledHolding := false
  emptyTurn := false
  continued := false
  settlements := 0
  heldRecord := false
  wroteDuringCompaction := false
  compactLive := false
  overlapped := false
  retryCancelled := false
  retryAfterCancel := false
}

/- The emission of a settlement, inside the critical section that produced it. -/
procedure EmitSettled (aborted : Bool) {
  if unsettled = 0 then
    orderBroken := true
  else
    unsettled := unsettled - 1
  if ¬ aborted ∧ ¬ (k.steering.isEmpty ∧ k.followUp.isEmpty) then
    settledQueued := true
  if ¬ k.pendingBash.isEmpty then
    settledHolding := true
  settlements := settlements + 1
}

-- Reader: `prompt` (`Rpc.lean`, `handle`). Takes the lifecycle mutex and reads `compacting`.
action PromptLock (behavior : Option Bool) {
  require rpc = RIdle ∧ holder = nobody
  require prompts < maxPrompts
  require behavior = none ∨ queued < maxQueued
  prompts := prompts + 1
  promptMsg := prompts + 10 * queued
  promptBehavior := behavior
  holder := reader
  if k.compacting then
    holder := nobody
  else
    rpc := RPrompt
}

-- Reader: the `prompt` event, after extension commands and the user message.
action PromptEvent {
  require rpc = RPrompt
  let r := LeanPi.Lifecycle.lifecycleStep variant k (.prompt promptBehavior promptMsg)
  k := r.1
  if isQueuedOrRejected r.2 then
    if promptBehavior ≠ none then
      queued := queued + 1
    holder := nobody
    rpc := RIdle
  else
    rpc := RPreflight
}

-- Reader: `startPrompt` clears `Runtime.cancelled` after preflight.
action Preflight {
  require rpc = RPreflight
  rtCancelled := false
  rpc := RStart
}

-- Reader: the `start` event acknowledges the prompt, then the task starts and the mutex is released.
action Start {
  require rpc = RStart
  let r := LeanPi.Lifecycle.lifecycleStep variant k .start
  k := r.1
  if isStarted r.2 then
    if unsettled > 0 then
      orderBroken := true
    if compactLive then
      overlapped := true
    unsettled := unsettled + 1
    abortedRun := false
    retryCancelled := false
    active := promptTask
    retries := 0
    wpc := WBegin
    turns := 0
    wasAborted := false
    fresh := true
    toolsPending := false
  holder := nobody
  rpc := RIdle
}

-- Reader: `steer` and `follow_up` queue under the lifecycle mutex.
action Enqueue (followUp : Bool) {
  require rpc = RIdle ∧ holder = nobody
  require queued < maxQueued
  queued := queued + 1
  k := (LeanPi.Lifecycle.lifecycleStep variant k (.enqueue followUp (100 + queued))).1
}

-- Production takes the lifecycle mutex before publishing either cancellation signal.
-- The old RPC path wrote both flags before it recorded the abort in the kernel.
procedure RequestAbort {
  if k.busy then
    abortedRun := true
  if variant.abortContinues then
    rtCancelled := true
    rpc := RAbortRetryFlag
  else
    holder := reader
    k := (LeanPi.Lifecycle.lifecycleStep variant k .abort).1
    rpc := RAbortFlag
}

action Abort {
  require withAbort
  require rpc = RIdle ∧ (variant.abortContinues ∨ holder = nobody)
  require aborts < 1
  aborts := aborts + 1
  forCompact := false
  RequestAbort
}

action AbortFlag {
  require rpc = RAbortFlag
  holder := nobody
  rtCancelled := true
  rpc := RAbortRetryFlag
}

action AbortRetryFlag {
  require rpc = RAbortRetryFlag
  retryAborted := true
  if variant.abortContinues then
    rpc := RAbortKernel
  else
    rpc := RAbortWait
}

action AbortKernel {
  require rpc = RAbortKernel
  k := (LeanPi.Lifecycle.lifecycleStep variant k .abort).1
  rpc := RAbortWait
}

-- `jobs.stop` waits for the task that `jobs.active` holds, then forgets it.
action AbortWait {
  require rpc = RAbortWait
  require active = promptTask → wpc = WOff
  require active = compactTask → cpc = CIdle
  active := noTask
  if forCompact then
    rpc := RCompactClear
  else
    rpc := RIdle
}

-- Reader: `abort_retry` reads `Runtime.retrying`, then sets `Runtime.retryAborted`.
action AbortRetry {
  require withRetry
  require rpc = RIdle
  require abortRetries < 1
  abortRetries := abortRetries + 1
  if retrying then
    rpc := RAbortRetryWrite
}

action AbortRetryWrite {
  require rpc = RAbortRetryWrite
  retryAborted := true
  if wpc = WRetryWait then
    retryCancelled := true
  rpc := RIdle
}

-- Reader: `clear_queue`, without the lifecycle mutex.
action Clear {
  require withClear
  require rpc = RIdle
  require clears < 1
  clears := clears + 1
  k := (LeanPi.Lifecycle.lifecycleStep variant k .clear).1
}

-- Reader: `compact` stops the active task (`jobs.stop`, as `abort` does), clears
-- `Runtime.cancelled`, marks a manual compaction and starts its task.
action Compact {
  require rpc = RIdle ∧ (variant.abortContinues ∨ holder = nobody)
  require compacts < maxCompacts
  compacts := compacts + 1
  forCompact := true
  RequestAbort
}

action CompactClear {
  require rpc = RCompactClear
  rtCancelled := false
  rpc := RCompactBegin
}

/- The new task replaces `jobs.active`. An earlier compact task that has not run its `finally`
keeps running. -/
action CompactBegin {
  require rpc = RCompactBegin
  let r := LeanPi.Lifecycle.lifecycleStep variant k (.compactBegin true)
  k := r.1
  if compactionGen r.2 > 0 then
    if cpc ≠ CIdle then
      staleTasks := staleTasks ++ [(cgen, cgen2, cpc)]
    if wpc ≠ WOff then
      overlapped := true
    cgen := compactionGen r.2
    cpc := CRun
    active := compactTask
    compactLive := true
  rpc := RIdle
}

/- The task's `Runtime.compact` marks compaction (as for any reason), summarizes and ends it. It
can also throw before it marks compaction. -/
action CompactRun (ok : Bool) {
  require cpc = CRun
  if ok then
    let r := LeanPi.Lifecycle.lifecycleStep variant k (.compactBegin false)
    k := r.1
    cgen2 := compactionGen r.2
    cpc := CEnd
  else
    cpc := CRespond
}

action CompactEnd {
  require cpc = CEnd
  k := (LeanPi.Lifecycle.lifecycleStep variant k (.compactEnd cgen2)).1
  compactLive := false
  cpc := CNotify
}

-- A reader can start a prompt between release, compaction_end and the response.
action CompactNotify {
  require cpc = CNotify
  cpc := CInnerFinally
}

action CompactInnerFinally {
  require cpc = CInnerFinally
  k := (LeanPi.Lifecycle.lifecycleStep variant k (.compactEnd cgen2)).1
  cpc := CRespond
}

action CompactRespond {
  require cpc = CRespond
  cpc := CTail
}

-- The task responds, then its `finally` ends the compaction its command began.
action CompactDone {
  require cpc = CTail
  compactLive := false
  k := (LeanPi.Lifecycle.lifecycleStep variant k (.compactEnd cgen)).1
  cpc := CIdle
}

action StaleEnd {
  require ¬ staleTasks.isEmpty
  let (outer, inner, phase) := staleTasks.headD (0, 0, CTail)
  if phase = CTail then
    k := (LeanPi.Lifecycle.lifecycleStep variant k (.compactEnd outer)).1
    staleTasks := staleTasks.tail
  else
    if phase = CInnerFinally then
      k := (LeanPi.Lifecycle.lifecycleStep variant k (.compactEnd inner)).1
    let next := if phase = CNotify then CInnerFinally else if phase = CInnerFinally then CRespond else CTail
    staleTasks := (outer, inner, next) :: staleTasks.tail
}

-- Reader: `bash` starts a task.
action Bash {
  require rpc = RIdle
  require bashes < maxBash
  bashes := bashes + 1
  running := running + 1
}

-- A bash task records its result under the lifecycle mutex (`Runtime.recordBash`).
action Record {
  require running > 0 ∧ holder = nobody
  running := running - 1
  let r := LeanPi.Lifecycle.lifecycleStep variant k (.record (bashes - running))
  if k.busy then
    heldRecord := true
  if k.compacting ∧ flushed r.2 then
    wroteDuringCompaction := true
  k := r.1
}

-- The prompt task (`Runtime.submit`, `Agent.runMessages`).
action Begin {
  require wpc = WBegin
  k := (LeanPi.Lifecycle.lifecycleStep variant k .runBegin).1
  wpc := WDrain0
}

/- `Agent.runMessages` drains the steering queue first, unless the run starts with the steering
messages that the end of the previous run took (`drainSteeringFirst`). -/
action Drain0 {
  require wpc = WDrain0
  if steered then
    steered := false
  else
    let r := LeanPi.Lifecycle.lifecycleStep variant k (.drain .oneAtATime true)
    k := r.1
    if ¬ (delivered r.2).isEmpty then
      fresh := true
  wpc := WTurn
}

/- One provider call. It returns at once when it sees a cancellation. -/
action Turn (o : outcome) {
  require wpc = WTurn
  let cancelled := rtCancelled || k.cancelled
  if cancelled then
    wasAborted := true
    wpc := WEnd
  else
    require o ≠ tools ∨ turns < maxTurns
    require o ≠ throws ∨ withThrow
    require o ≠ fails ∨ (withRetry ∧ retries < 1)
    if o = tools then
      turns := turns + 1
    if abortedRun then
      workAfterAbort := true
    if ¬ fresh then
      emptyTurn := true
    fresh := false
    if o = throws then
      wpc := WFail
    else
      if o = fails then
        failedReply := true
        wpc := WEnd
      else
        toolsPending := decide (o = tools)
        wpc := WAfter
}

/- After a turn: stop if cancelled, then drain the steering queue. -/
action After {
  require wpc = WAfter
  if rtCancelled || k.cancelled then
    wasAborted := true
    wpc := WEnd
  else
    let r := LeanPi.Lifecycle.lifecycleStep variant k (.drain .oneAtATime true)
    k := r.1
    if ¬ (delivered r.2).isEmpty ∨ toolsPending then
      fresh := true
      wpc := WTurn
    else
      wpc := WFollow
}

action Follow {
  require wpc = WFollow
  let r := LeanPi.Lifecycle.lifecycleStep variant k (.drain .oneAtATime false)
  k := r.1
  if (delivered r.2).isEmpty then
    wpc := WEnd
  else
    fresh := true
    wpc := WTurn
}

/- The end of `runMessages`. After a retryable error, `submit` waits to retry unless the run was
aborted (`Runtime.submit`, `waitRetry`). -/
action End {
  require wpc = WEnd
  k := (LeanPi.Lifecycle.lifecycleStep variant k .runEnd).1
  if failedReply ∧ ¬ (wasAborted || rtCancelled) ∧ retries < 1 then
    wpc := WRetry1
  else
    wpc := WSettle
  failedReply := false
}

-- `waitRetry`: clear `Runtime.retryAborted`, set `Runtime.retrying`, wait, then clear it.
action Retry1 {
  require wpc = WRetry1
  retryAborted := false
  retryCancelled := false
  wpc := WRetry2
}

action Retry2 {
  require wpc = WRetry2
  retrying := true
  wpc := WRetryWait
}

action RetryWait {
  require wpc = WRetryWait
  resumed := ¬ (retryAborted || rtCancelled)
  wpc := WRetryDone
}

action RetryDone {
  require wpc = WRetryDone
  retrying := false
  if resumed then
    if retryCancelled then
      retryAfterCancel := true
    retries := retries + 1
    fresh := true
    wpc := WBegin
  else
    wpc := WSettle
}

/- The end of the run under the lifecycle mutex (`RpcSession.lean`, the end of `submit`). The
first `settle` may release held bash records; they are written before the second. -/
action Settle {
  require wpc = WSettle ∧ holder = nobody
  holder := worker
  let aborted := wasAborted || rtCancelled
  let r := LeanPi.Lifecycle.lifecycleStep variant k (.settle false aborted .oneAtATime .oneAtATime)
  k := r.1
  if flushed r.2 then
    wpc := WSettle2
  else
    if isSettled r.2 then
      EmitSettled (settledAborted r.2)
      holder := nobody
      wpc := WOff
    else
      if isContinue r.2 then
        if abortedRun then
          workAfterAbort := true
        if ¬ (continueMessages r.2).isEmpty ∨ ¬ k.steering.isEmpty then
          fresh := true
        steered := continueSteering r.2 && ¬ (continueMessages r.2).isEmpty
        continued := true
        wpc := WCont
      else
        holder := nobody
        wpc := WOff
}

action Settle2 {
  require wpc = WSettle2
  let aborted := wasAborted || rtCancelled
  let r := LeanPi.Lifecycle.lifecycleStep variant k (.settle false aborted .oneAtATime .oneAtATime)
  k := r.1
  if isSettled r.2 then
    EmitSettled (settledAborted r.2)
    holder := nobody
    wpc := WOff
  else
    if isContinue r.2 then
      if abortedRun then
        workAfterAbort := true
      if ¬ (continueMessages r.2).isEmpty ∨ ¬ k.steering.isEmpty then
        fresh := true
      steered := continueSteering r.2 && ¬ (continueMessages r.2).isEmpty
      continued := true
      wpc := WCont
    else
      holder := nobody
      wpc := WOff
}

/- Continue: clear `Runtime.cancelled`, then (with `separateDrain`) drain the follow-up queue,
still under the lifecycle mutex, then start the next `runMessages`. -/
action Cont {
  require wpc = WCont
  rtCancelled := false
  if variant.separateDrain then
    wpc := WContDrain
  else
    holder := nobody
    wpc := WBegin
}

action ContDrain {
  require wpc = WContDrain
  let r := LeanPi.Lifecycle.lifecycleStep variant k (.drain .oneAtATime false)
  k := r.1
  if ¬ (delivered r.2).isEmpty then
    fresh := true
  holder := nobody
  wpc := WBegin
}

/- The prompt task threw. With `splitFail` (the old error exit) it clears `busy` in one step and
emits its settlement later, without the lifecycle mutex; otherwise it settles under the mutex,
writing held bash records first. -/
action Fail {
  require wpc = WFail
  require variant.splitFail ∨ holder = nobody
  k := (LeanPi.Lifecycle.lifecycleStep variant k .runEnd).1
  if variant.splitFail then
    k := (LeanPi.Lifecycle.lifecycleStep variant k (.fail false false)).1
    tail := tail + 1
    wpc := WOff
  else
    holder := worker
    let r := LeanPi.Lifecycle.lifecycleStep variant k (.fail rtCancelled true)
    k := r.1
    if flushed r.2 then
      wpc := WFail2
    else
      if isSettled r.2 then
        EmitSettled (settledAborted r.2)
      holder := nobody
      wpc := WOff
}

action Fail2 {
  require wpc = WFail2
  let r := LeanPi.Lifecycle.lifecycleStep variant k (.fail rtCancelled true)
  k := r.1
  if isSettled r.2 then
    EmitSettled (settledAborted r.2)
  holder := nobody
  wpc := WOff
}

/- The old error exit's emission, with no lock. -/
action Tail {
  require tail > 0
  let r := LeanPi.Lifecycle.lifecycleStep variant k (.emitOwed rtCancelled)
  k := r.1
  if isSettled r.2 then
    EmitSettled (settledAborted r.2)
  tail := tail - 1
}

safety [settlement_order] checkOrder → ¬ orderBroken
safety [abort_stops_run] checkAbort → ¬ workAfterAbort
safety [continuations] checkQueued → ¬ settledQueued
safety [bash_flushed] checkBash → ¬ settledHolding
safety [no_empty_turn] checkEmpty → ¬ emptyTurn
safety [exclusion] checkExclusion → ¬ overlapped
safety [retry_cancelled] checkRetry → ¬ retryAfterCancel

-- Reachability canaries: a run with `canary := n` must report a violation of canary n.
invariant [canary_settles] canary = 1 → settlements < 2
invariant [canary_continues] canary = 2 → ¬ continued
invariant [canary_holds] canary = 3 → ¬ heldRecord
invariant [canary_aborts] canary = 4 → ¬ (abortedRun ∧ settlements > 0)
invariant [canary_compacts] canary = 5 → ¬ wroteDuringCompaction
invariant [canary_stale_compact] canary = 6 → ¬ (¬ staleTasks.isEmpty ∧ wpc ≠ WOff)
invariant [canary_retry_cancel] canary = 7 → ¬ retryCancelled

-- Liveness: once input stops (the budgets) and the provider keeps returning, a fairly scheduled
-- prompt task settles every acknowledged prompt.
temporal (only := check) [settles]
  𝒲ℱ PromptEvent ∧ 𝒲ℱ Preflight ∧ 𝒲ℱ Start ∧ 𝒲ℱ AbortFlag ∧ 𝒲ℱ AbortRetryFlag ∧ 𝒲ℱ AbortKernel ∧
  𝒲ℱ AbortWait ∧ 𝒲ℱ AbortRetryWrite ∧ 𝒲ℱ CompactClear ∧ 𝒲ℱ CompactBegin ∧ 𝒲ℱ CompactRun ∧
  𝒲ℱ CompactEnd ∧ 𝒲ℱ CompactNotify ∧ 𝒲ℱ CompactInnerFinally ∧ 𝒲ℱ CompactRespond ∧
  𝒲ℱ CompactDone ∧ 𝒲ℱ StaleEnd ∧ 𝒲ℱ Retry1 ∧ 𝒲ℱ Retry2 ∧ 𝒲ℱ RetryWait ∧
  𝒲ℱ RetryDone ∧
  𝒲ℱ Record ∧ 𝒲ℱ Begin ∧ 𝒲ℱ Drain0 ∧ 𝒲ℱ Turn ∧ 𝒲ℱ After ∧ 𝒲ℱ Follow ∧ 𝒲ℱ End ∧ 𝒲ℱ Settle ∧
  𝒲ℱ Settle2 ∧ 𝒲ℱ Cont ∧ 𝒲ℱ ContDrain ∧ 𝒲ℱ Fail ∧ 𝒲ℱ Fail2 ∧ 𝒲ℱ Tail →
  □ (⌜ unsettled > 0 ⌝ → ◇ ⌜ unsettled = 0 ⌝)

-- A state with no successor is a deadlock.
termination [quiet] rpc = RIdle ∧ wpc = WOff ∧ tail = 0 ∧ running = 0 ∧ holder = nobody ∧
  cpc = CIdle ∧ staleTasks.isEmpty

#gen_spec

-- Runs.

-- R1, old behaviour: an abort during a run stops it before another turn fails.
-- ledger: R1 failing
/-- error: ❌ Violation: safety_failure (violates: abort_stops_run) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := { LeanPi.Lifecycle.Variant.real with abortContinues := true },
    maxPrompts := 1, maxQueued := 1, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := true, withClear := false, withThrow := false, withRetry := true,
    checkOrder := false, checkAbort := true, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := true, canary := 0 }

-- R1, production: an abort during a run stops it before another turn.
-- ledger: R1 verdict
/-- info: ✅ No violation (explored 7354 states) -/
#guard_msgs in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 1, maxQueued := 1, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := true, withClear := false, withThrow := false, withRetry := true,
    checkOrder := false, checkAbort := true, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := true, canary := 0 }

-- R2, old behaviour: each acknowledged prompt settles before the next is acknowledged fails.
-- ledger: R2 failing
/-- error: ❌ Violation: safety_failure (violates: settlement_order) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := { LeanPi.Lifecycle.Variant.real with splitFail := true },
    maxPrompts := 2, maxQueued := 0, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := false, withClear := false, withThrow := true, withRetry := false,
    checkOrder := true, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 0 }

-- R2, production: each acknowledged prompt settles before the next is acknowledged.
-- ledger: R2 verdict
/-- info: ✅ No violation (explored 42 states) -/
#guard_msgs in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 2, maxQueued := 0, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := false, withClear := false, withThrow := true, withRetry := false,
    checkOrder := true, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 0 }

-- R4, old behaviour: no settlement while a bash record is held fails.
-- ledger: R4 failing
/-- error: ❌ Violation: safety_failure (violates: bash_flushed) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := { LeanPi.Lifecycle.Variant.real with failKeepsBash := true },
    maxPrompts := 1, maxQueued := 0, maxTurns := 0, maxBash := 1, maxCompacts := 0,
    withAbort := false, withClear := false, withThrow := true, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := true, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 0 }

-- R4, production: no settlement while a bash record is held.
-- ledger: R4 verdict
/-- info: ✅ No violation (explored 50 states) -/
#guard_msgs in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 1, maxQueued := 0, maxTurns := 0, maxBash := 1, maxCompacts := 0,
    withAbort := false, withClear := false, withThrow := true, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := true, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 0 }

-- R7, old behaviour: every turn has new input fails.
-- ledger: R7 failing
/-- error: ❌ Violation: safety_failure (violates: no_empty_turn) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := { LeanPi.Lifecycle.Variant.real with separateDrain := true },
    maxPrompts := 1, maxQueued := 1, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := false, withClear := true, withThrow := false, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := true, checkExclusion := false,
    checkRetry := false, canary := 0 }

-- R7, production: every turn has new input.
-- ledger: R7 verdict
/-- info: ✅ No violation (explored 326 states) -/
#guard_msgs in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 1, maxQueued := 1, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := false, withClear := true, withThrow := false, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := true, checkExclusion := false,
    checkRetry := false, canary := 0 }

-- R8, old behaviour: no prompt runs during a `compact` command fails.
-- ledger: R8 failing
/-- error: ❌ Violation: safety_failure (violates: exclusion) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := { LeanPi.Lifecycle.Variant.real with staleCompactEnd := true },
    maxPrompts := 2, maxQueued := 0, maxTurns := 0, maxBash := 0, maxCompacts := 2,
    withAbort := false, withClear := false, withThrow := false, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := true,
    checkRetry := false, canary := 0 }

-- R8, production: no prompt runs during a `compact` command.
-- ledger: R8 verdict
/-- info: ✅ No violation (explored 3919 states) -/
#guard_msgs in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 2, maxQueued := 0, maxTurns := 0, maxBash := 0, maxCompacts := 2,
    withAbort := false, withClear := false, withThrow := false, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := true,
    checkRetry := false, canary := 0 }

-- R3, production: a failed prompt settles as not aborted with a message queued.
-- ledger: R3 failing
/-- error: ❌ Violation: safety_failure (violates: continuations) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 1, maxQueued := 1, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := false, withClear := false, withThrow := true, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := true,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 0 }

-- R3, with `failReportsQueued`: such a settlement reports `aborted = true`.
-- ledger: R3 passing
/-- info: ✅ No violation (explored 175 states) -/
#guard_msgs in
#model_check interpreted {}
  { variant := { LeanPi.Lifecycle.Variant.real with splitFail := false, failReportsQueued := true },
    maxPrompts := 1, maxQueued := 1, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := false, withClear := false, withThrow := true, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := true,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 0 }

-- Canary: two prompts settle.
-- ledger: L9 canary
/-- error: ❌ Violation: safety_failure (violates: canary_settles) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 2, maxQueued := 0, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := false, withClear := false, withThrow := false, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 1 }

-- Canary: the end of a run continues with a queued message.
-- ledger: R7 canary
/-- error: ❌ Violation: safety_failure (violates: canary_continues) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 1, maxQueued := 1, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := false, withClear := true, withThrow := false, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 2 }

-- Canary: a bash record is held during a run.
-- ledger: R4 canary
/-- error: ❌ Violation: safety_failure (violates: canary_holds) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 1, maxQueued := 0, maxTurns := 0, maxBash := 1, maxCompacts := 0,
    withAbort := false, withClear := false, withThrow := true, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 3 }

-- Canary: a run aborted while busy settles.
-- ledger: R1 canary
/-- error: ❌ Violation: safety_failure (violates: canary_aborts) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 1, maxQueued := 1, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := true, withClear := false, withThrow := false, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 4 }

-- Canary: a bash record is written during the `compact` command.
-- ledger: R5 canary
/-- error: ❌ Violation: safety_failure (violates: canary_compacts) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 1, maxQueued := 0, maxTurns := 0, maxBash := 1, maxCompacts := 1,
    withAbort := false, withClear := false, withThrow := false, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 5 }

-- Canary: two prompts settle, the first after a failure.
-- ledger: R2 canary
/-- error: ❌ Violation: safety_failure (violates: canary_settles) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 2, maxQueued := 0, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := false, withClear := false, withThrow := true, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 1 }

-- Canary: a prompt starts while an earlier compact task has not run its `finally`.
-- ledger: R8 canary
/-- error: ❌ Violation: safety_failure (violates: canary_stale_compact) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 2, maxQueued := 0, maxTurns := 0, maxBash := 0, maxCompacts := 2,
    withAbort := false, withClear := false, withThrow := false, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 6 }

-- Canary: an `abort_retry` lands during the retry wait.
-- ledger: L3 canary
/-- error: ❌ Violation: safety_failure (violates: canary_retry_cancel) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 1, maxQueued := 0, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := false, withClear := false, withThrow := false, withRetry := true,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 7 }

-- L9: every acknowledged prompt settles, with aborts, failures, a retry and queued messages.
-- ledger: L9 verdict
/-- info: ✅ No liveness violation (checked 1 properties, explored 60318 product states) -/
#guard_msgs in
#temporal_check [settles] interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 2, maxQueued := 1, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := true, withClear := false, withThrow := true, withRetry := true,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 0 }

-- L9: every acknowledged prompt settles, with tool calls, bash, `clear_queue` and `compact`.
-- ledger: L9 verdict
/-- info: ✅ No liveness violation (checked 1 properties, explored 87993 product states) -/
#guard_msgs in
#temporal_check [settles] interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 1, maxQueued := 1, maxTurns := 1, maxBash := 1, maxCompacts := 1,
    withAbort := false, withClear := true, withThrow := false, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 0 }

-- L9 mutant: an end of run that continues with empty queues never settles.
-- ledger: L9 mutant
/-- error: ❌ Violation: liveness_failure (violates: settles) -/
#guard_msgs (substring := true) in
#temporal_check [settles] interpreted {}
  { variant := { LeanPi.Lifecycle.Variant.real with continueWhenEmpty := true },
    maxPrompts := 1, maxQueued := 0, maxTurns := 0, maxBash := 0, maxCompacts := 0,
    withAbort := false, withClear := false, withThrow := false, withRetry := false,
    checkOrder := false, checkAbort := false, checkQueued := false,
    checkBash := false, checkEmpty := false, checkExclusion := false,
    checkRetry := false, canary := 0 }

-- Combined production run with one compact command. The two-compact R8 runs above check stale cleanup.
/-- info: ✅ No violation (explored 10461506 states) -/
#guard_msgs in
#model_check interpreted {}
  { variant := LeanPi.Lifecycle.Variant.real,
    maxPrompts := 2, maxQueued := 1, maxTurns := 1, maxBash := 1, maxCompacts := 1,
    withAbort := true, withClear := true, withThrow := true, withRetry := true,
    checkOrder := true, checkAbort := true, checkQueued := false,
    checkBash := true, checkEmpty := true, checkExclusion := true,
    checkRetry := true, canary := 0 }


end Lifecycle
