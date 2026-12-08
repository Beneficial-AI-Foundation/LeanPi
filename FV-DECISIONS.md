# Verification decisions

Each entry records a question that the verification work had to answer, the default taken, the
evidence, and the one-line change that flips it. Rows of `FV-LEDGER.md` cite these entries by
number.

Pi's behaviour is read from the published 1.5.2 packages: `@earendil-works/pi-coding-agent`,
`@earendil-works/pi-agent-core` and `@earendil-works/pi-ai`. Paths below are relative to the
package root, and the quoted lines are from those files.

## D1. How a Veil model uses a kernel

- **Question.** Can a Veil action call a LeanPi `step` function without `SRC/LEAN/CODE/LeanPi/` importing Veil?
- **Default.** Yes. The kernels are ordinary (non-`module`) files in `SRC/LEAN/CODE/LeanPi/`, and the
  specifications that use them are ordinary files too, starting with `import Veil`. Lean 4.35
  refuses a `module` file that imports a non-`module` one, so a spec that imports a kernel cannot
  be a `module`. Interpreted `#model_check` and `#temporal_check` both work this way.
- **Evidence.** `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean` imports `CODE.LeanPi.Lifecycle` and calls
  `lifecycleStep` in every action that touches the kernel state.
- **Compiled checking.** Not available. Veil compiles a checker only for a `module` file, and the
  compiled checker links the package's C library, whose sources do not compile in the sandbox
  (`lean.h` cannot find `stddef.h`, and `SRC/LEAN/c/shim.c` needs the macOS SDK). Moving `-lyaml` from the
  package to the executables does not change this, so the lakefile is unchanged.
- **Flip.** Make a kernel a `module` with public, unexposed definitions; its spec can then be a
  `module` and use `#model_check compiled` once the C library builds on the host.

## D2. RPC abort with a queued follow-up

- **Question.** After an RPC `abort`, does the run go on with a follow-up that was queued
  before the abort?
- **Default.** No: the run stops, settles as aborted, and keeps the queued messages for the next
  prompt. This fixes the earlier behaviour (row R1).
- **Evidence.** Pi's `abort()` only records the request (`dist/core/agent-session.js:2073-2083`):
  `if (this._isAgentRunActive) { this._agentRunAbortRequested = true; }` and
  `this.agent.abort(); await this.waitForIdle();`. The run loop stops on it
  (`dist/core/agent-session.js:1514`): `while (!this._agentRunAbortRequested) {`, and so does the
  agent loop, without reading the follow-up queue (`pi-agent-core/dist/agent-loop.js:148-153`):
  `if (message.stopReason === "error" || message.stopReason === "aborted") { ... return; }`.
  Nothing in `abort()` clears the queues; `clearQueue()` is a separate command
  (`dist/core/agent-session.js:2046-2053`). Before the fix, LeanPi's end of run continued
  whenever a queue was not empty and cleared `Runtime.cancelled`
  (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean`, run R1 on the old behaviour: prompt, steer, abort, turn, end,
  settle, continue, then the kernel abort lands and the next turn starts uncancelled).
  Recording the kernel abort after setting the external flag also allowed a settlement that
  already saw cancellation to take a queued follow-up. LeanPi now records the kernel abort
  first and sets the flag under the same lifecycle mutex as the continuation claim. If the
  abort gets the mutex first, settlement leaves the follow-up queued (`lateAbortRecord` pins
  the old order). This ordering covers the settlement claim. Inside an active agent turn,
  cancellation is read before separate steering and follow-up drains (`SRC/LEAN/CODE/LeanPi/Agent.lean:214–222`).
  A reader abort between the read and drain can still precede a queued message emission.
- **Flip.** Moving the two flag writes ahead of the kernel abort outside the mutex restores
  the split schedule. `abortContinues := true` restores continuation after a recorded abort.

## D3. The settlement of a failed prompt

- **Question.** When the prompt task throws, can the next prompt be acknowledged before the
  failed prompt's `agent_settled`?
- **Default.** No: the failed prompt clears `busy` and emits its settlement in one kernel step,
  under the lifecycle mutex. This fixes the earlier behaviour (row R2).
- **Evidence.** Pi emits the settlement in the run's `finally`
  (`dist/core/agent-session.js:1528-1535`) through `_emitAgentSettled`, which sets
  `this._isAgentRunActive = false;` and emits `agent_settled` with no I/O in between when no
  extension handles `agent_settled` (`dist/core/agent-session.js:738-746`); JavaScript runs no
  other command in that interval. LeanPi has no `agent_settled` extension hook. Before the fix,
  the task cleared `busy` and then emitted without a lock, so the reader could acknowledge a new
  prompt in between (minimized trace: prompt, start, turn throws, fail, prompt, start).
- **Flip.** Two lines: `splitFail := true` in `Variant.real`, and in `Rpc.startPrompt` the old
  error exit (`.fail` then `.emitOwed`, without the lifecycle mutex) in place of
  `rt.failRun`.

## D4. Queued messages when a prompt fails

- **Question.** When the prompt task throws with messages still queued, does its run deliver
  them, clear them, or report the settlement as aborted?
- **Default.** None of these: the settlement reports `aborted` as before and the messages stay
  queued for the next prompt, as in Pi. The property "a settlement reported as not aborted leaves
  both queues empty" stays pinned as failing (rows L6 and R3).
- **Evidence.** The failure in this row escapes the agent call to the session. Pi catches an
  executor error with `await this.handleRunFailure(error, abortController.signal.aborted);`
  and emits an error turn (`pi-agent-core/dist/agent.js:358–365,380–383`). If those emissions
  succeed, the session can continue with queued input (`dist/core/agent-session.js:1513–1519,
  1626–1628`, `return !this._agentRunAbortRequested && this.agent.hasQueuedMessages();`).
  If the error escapes, for example when persisting the error turn also throws, the session
  skips that loop. Its `finally` calls `await this._emitAgentSettled();` after the flushes,
  with `const aborted = this._agentRunAbortRequested;` (same file, lines 1528–1535, 738–745).
  LeanPi's trace queues a follow-up, starts a prompt and raises an escaping error. With
  successful settlement output and no abort, it settles with the follow-up still queued.
- **Flip.** `failReportsQueued := true` in `Variant.real`: such a settlement then reports
  `aborted = true` (`reportsQueued_continuations` proves the property for that variant).

## D5. Held bash records when a prompt fails

- **Question.** Are bash records held during a run written when the prompt task throws?
- **Default.** Yes, before the settlement; if writing them fails, they stay held and the run
  still settles. This fixes the earlier behaviour (row R4).
- **Evidence.** Pi's run `finally` calls `this._flushPendingBashMessages();` before
  `await this._emitAgentSettled();` (`dist/core/agent-session.js:1533-1535`). Before the fix,
  LeanPi's error exit left them held until the next bash record or session switch (trace: prompt,
  start, bash, record held, turn throws, fail, settled while a record is held).
  On a write failure Pi throws from `this.sessionManager.appendMessage(bashMessage);` before
  `this._pendingBashMessages = [];` (same file, lines 3328–3335). The session manager rolls
  back the failed entry and executes `throw error;` (`dist/core/session-manager.js:813–830`).
  Pi retains the whole list and skips settlement. LeanPi restores the unwritten suffix and
  settles. The moved-file RPC fixture exercises this divergence. The kernel and model
  check the flush decision and ordering, assuming the append succeeds.
- **Flip.** `failKeepsBash := true` in `Variant.real`.

## D6. A `clear_queue` between the end of a run and its drain

- **Question.** Can the end of a run decide to continue and then find the queue empty?
- **Default.** No: the end of a run takes the next queued messages in the same kernel step that
  decides to continue. This fixes the earlier behaviour (row R7), which the model found.
- **Evidence.** Pi awaits the decision, `if (await this._handlePostAgentRun()) {`, and then
  calls `await this.agent.continue();` (`dist/core/agent-session.js:1515–1519`). For an
  assistant tail, `const queuedSteering = this.steeringQueue.drain();` precedes
  `const queuedFollowUps = this.followUpQueue.drain();`. Empty queues reach
  `throw new Error("Cannot continue from message role: assistant");`
  (`pi-agent-core/dist/agent.js:262–274`). Before the fix, LeanPi read the queues
  and drained them in two critical sections, so a `clear_queue` in between started a turn with no
  new message (trace: prompt, start, turn, follow-up queued, end, settle continues, clear, drain
  finds nothing, the next turn has no input).
- **Steering.** When the end of a run continues with steering messages, it takes them as well,
  and `Agent.runMessages` then skips its first drain of the steering queue
  (`drainSteeringFirst := false`), so one-at-a-time mode still delivers one steering message per
  turn and no system-prompt update is computed for them. Pi emits
  `await emit({ type: "agent_start" });` before `await emit({ type: "message_start", message });`
  (`pi-agent-core/dist/agent-loop.js:55–59`). The session removes the matching steering
  message on user message start and calls `this._emitQueueUpdate();`
  (`dist/core/agent-session.js:786–793`). LeanPi emits the continuation's steering
  `queue_update` after `agent_start` and before the first user message.
- **Flip.** `separateDrain := true` in `Variant.real`.

## D7. Appends during the RPC `compact` command

- **Question.** RPC `compact` runs with `busy = false`, so bash records and `set_model`,
  `set_thinking_level` and `set_session_name` append to the session during summarization. Are
  they lost?
- **Default.** No change: refuted (row R5). The compaction commits its entry with
  `Runtime.appendEntry` on the live session (`RpcSession.lean`, `compactSession ... (some
  rt.appendEntry)`), so the entry is appended after those records, which stay after
  `firstKeptEntryId` on the active branch. `Session.projectEntries_split` proves that projection
  keeps every eligible entry between `firstKeptEntryId` and the compaction, and a record is
  eligible (only system messages and earlier compactions are not). Pi also appends a bash record
  at once while no run is active (`dist/core/agent-session.js:3299-3305`).
- **Flip.** Not applicable: no behaviour was changed.

## D8. Interactive compaction and the session reference

- **Question.** Interactive mode keeps the live session in an unsynchronized `IO.Ref`, and
  compaction writes back a value read before summarization. Can that lose a concurrent write?
- **Default.** No change: refuted (row R6). Only the worker writes the reference while the UI is
  running a request or a compaction: the UI refuses the session commands while running
  (`Interactive.busyCommands`), the model and thinking cycle keys check `!state.running`, and the
  menus that change the session open only from those commands. Reads of an `IO.Ref` are atomic.
  Interactive prompt and manual compaction callbacks also take kernel admission before
  reading the live session and release it in a finally. Threshold compaction runs within the
  admitted prompt. The terminal UI itself is not modelled.
- **Flip.** Not applicable.

## D9. A prompt during compaction inside a run

- **Question.** Should an RPC `prompt` with `streamingBehavior` be rejected while the active run
  compacts its context?
- **Default.** Yes, as before: LeanPi rejects a prompt during any compaction. Pi rejects it only
  during a manual compaction or branch summary (`dist/core/agent-session.js:1712-1714`):
  `if (this._compactionAbortController !== undefined || this._branchSummaryAbortController !==
  undefined) { throw ... }`, and queues it during threshold or overflow compaction.
- **Flip.** In `Rpc.lean`'s `prompt` handler, test `(← rt.queues.read).manual` instead of
  `.compacting`.

## D10. `steer` and `follow_up` while idle

- **Question.** Should `steer` and `follow_up` be accepted when no run is active?
- **Default.** Yes, as before: they are queued and delivered by the next prompt's run. Pi queues
  them the same way (`dist/core/agent-session.js:1836-1851`, `_queueUserInput`, which does not
  check whether a run is active).
- **Flip.** Reject them in `Rpc.lean` when `(← rt.queues.read).busy` is false.

## D11. Flags that stay lock-free

- **Question.** Which run flags stay outside the lifecycle kernel?
- **Default.** `Runtime.cancelled`, `Runtime.retrying` and `Runtime.retryAborted` stay lock-free
  for readers. The abort writer sets `Runtime.cancelled` under the lifecycle mutex. Each write to one of them is its own action of the lifecycle model, which
  models one retry wait per run and the `abort_retry` command. Interactive mode's `Work.cancelled`
  and the terminal UI's `running`, `compacting` and `cancelling` belong to the terminal UI, which
  is out of scope.
- **Flip.** Move a flag into `LifecycleState` and give its writes kernel events.

## D12. Kernel checks that production never reaches

- **Question.** May the kernel refuse an event that production never sends in that state?
- **Default.** Yes, where the refusal makes a property hold for every event sequence: `start`
  refuses while busy or during a manual compaction, the `compact` command's `compactBegin`
  refuses while busy or while another manual compaction owns admission, `settle` does nothing when not busy, and a settlement reports `aborted`
  when the process was interrupted. In RPC mode the reader handles one
  command at a time and `compact` first waits for the active task (`Jobs.stop`), and
  `Terminal.interrupted` is sticky, so `aborted` already included it.
- **Flip.** Remove the check from `lifecycleStep`.

## D13. State fingerprints

- **Question.** Injective state fingerprints, or Veil's 63-bit hash?
- **Default.** The 63-bit hash, with a collision bound: if the hash behaves like a uniform
  function, a run that stores `n` states has a fingerprint collision with probability at most
  `n(n-1)/2^64`: below `6.0 * 10^-6` for the largest lifecycle run (10,461,506 states), below
  `3 * 10^-6` for the two auth.json lock threshold runs (5,487,352 and 7,181,163 states), and
  below `10^-7` for the others (at most 877,641 states). A collision could hide a state, so a
  passing run is a test with that error bound, not a proof.
- **Flip.** Pass `(fingerprintType := ...)` with an injective `StateFingerprint` instance.

## D14. What the lifecycle model assumes

- **Question.** Under which assumptions is eventual settlement checked?
- **Default.** Input stops (the command budgets are finite), every run has finite work (replies
  with tool calls and retries are limited), the provider returns (its call is a weakly fair
  action), and the threads are scheduled fairly (weak fairness on every action except the
  reader's choice of the next command). More than one retry per run, the retry delay, threshold
  and overflow compaction, `Terminal.interrupted` and failures to write the output channel are
  not modelled. The reader handles `prompt` (including streaming behavior), `steer`,
  `follow_up`, `abort`, `abort_retry`, `clear_queue`, `compact` and `bash`. Queue modes
  stay one-at-a-time. The session stays fixed. Queue-mode changes, session switching and
  reset, and changes to auto-compaction or retry settings are outside these runs.
  The combined run budgets one compact. The R8 instance budgets two.
- **Flip.** Remove a fairness assumption from the `settles` property; the check then reports a
  run that stops at that action.

## D15. The smoke specification's SMT check

- **Question.** `Smoke.lean` checked its inductive invariant with `#check_invariants`, which
  trusts cvc5. Keep it?
- **Default.** Keep it, with `set_option veil.smt.trust false`: Veil then rebuilds each of cvc5's
  answers (six goals here) as a Lean proof that the kernel checks, and the build prints no
  "Trusting SMT solver" warning. `scripts/fv-check.sh` allows `#check_invariants` only in a file
  with an enclosing unscoped false setting. It parses specification commands with Lean and
  rejects explicit true settings, including scoped overrides.
- **Flip.** Remove the `set_option` line (and the fv-check rule) to trust cvc5's answers again.

## D16. The constructor audit for kernel states

- **Question.** Proofs about a kernel state destructure it, so many generated constants refer to
  its private constructor. Pin each one?
- **Default.** No. A kernel witness names its kernel module and its theorem module. Constants of
  the kernel module, and theorems and matchers of the theorem module, may refer to the
  constructor; code anywhere else may only call the minters (the initial state and the step
  function), and the generated wrappers stay constructor-like, so calling them elsewhere fails
  the audit.
- **Flip.** Leave `kernel` and `proofs` unset in the witness entry of `SRC/LEAN/PROOF/LeanPiProofs/Code/ConstructorAudit.lean`, and pin the
  referrers the build then prints.

## D17. A `compact` task that ends late

- **Question.** RPC `compact` marks a manual compaction, and its task ends it twice: in
  `Runtime.compact`, then again in its own `finally`. A prompt can start between the two, after
  which `jobs.active` holds the prompt task. If another `compact` then begins before the first
  task's `finally` runs, can that `finally` end the second compaction?
- **Default.** No: each compaction gets a number when it begins, and an end clears the
  compaction flags only for the latest one. This fixes the earlier behaviour (row R8), which the
  model found.
- **Evidence.** Pi dispatches each line with `void handleInputLine(line);` and handles each
  compact with `const result = await session.compact(command.customInstructions);` before
  `return success(id, "compact", result);` (`dist/modes/rpc/rpc-mode.js:439–441,671–672`).
  Two idle calls can both pass `await this.abort();` before either assigns
  `this._compactionAbortController = new AbortController();` (`dist/core/agent-session.js:2326–2329`).
  Both use the shared field. Each finally calls `this._clearManualCompactionState();`, which
  sets `this._compactionAbortController = undefined;` (same file, lines 2307–2309, 2449–2451).
  LeanPi keeps its generation check, a deliberate divergence for overlapping commands.
- **Admission and output.** Pi calls `this._clearManualCompactionState();` immediately
  before its synchronous `this._emit({` for `compaction_end`, on success and failure (same
  file, lines 2416–2425, 2431–2439). Its comment explains that listeners may submit prompts.
  The RPC response follows the event. LeanPi releases admission at the same boundary, but
  another thread can start a prompt before the end event reaches stdout. L2 covers the
  manual operation up to release. The model separates release, notification, the inner
  finally, response and outer finally. Failure before the inner operation starts goes
  straight to the error response and releases admission in the outer finally.
- **Flip.** `staleCompactEnd := true` in `Variant.real`.

## D18. Which runtime steps the kernel events merge

- **Question.** The kernel turns runtime steps into events. Where one event covers steps that
  were separate before, can other threads tell?
- **Default.** Only steps that other threads cannot tell apart are merged, as follows.
  - **`prompt`.** It reads `busy` and queues the message, or decides that the prompt may start,
    in one step. Before, these were separate reads and writes under the lifecycle mutex. Only the
    error exit of a prompt task wrote `busy` without that mutex, and it only clears it. Clearing
    `busy` after the read but before the queueing reaches the same state as clearing it just
    after the event.
  - **`settle`.** It receives `aborted`, the process signal flag and the queue modes, read just
    before the event. Before, they were read during the end of the run. An abort or mode change
    that lands between the early and the late read gives an outcome that the merged event also
    gives, when the abort or mode change is ordered after it. The flags are written by single
    stores.
  - **Emissions.** A `started` acknowledgement and a settlement are now emitted inside the
    critical section of the event that produced them. They are still ordered against every
    other emission as before. The kernel mutex only fixes their order against kernel events,
    which is what the settlement-order property needs.
  - **Reads.** `get_state` reads `busy` and `compacting` in one read of the kernel state, after
    the queues.
- **Flip.** Not applicable: these are the kernel's shape, not behaviour.

## D19. A trailing batch of tool calls without results

- **Question.** `closePending` gave each open tool call a synthetic result before the next
  message, but not at the end of the history. Should a history that ends with unanswered calls
  have them closed?
- **Default.** Synthesize the missing results when a directly supplied or prepared history
  ends with open calls (row T1). After a crash, the normal resume paths append a new user
  message before the next conversational request. That boundary already closed the old batch.
- **Evidence.** Pi's `transformMessages` closes them at the end
  (`pi-ai/dist/api/transform-messages.js:210-211`): `// If the conversation ends with unresolved
  tool calls, synthesize results now.` `closePendingToolCalls();`.
- **Flip.** Call `Transcript.closePending` with `closeTrailing := false`.

## D20. A tool result that answers no open call

- **Question.** Should a tool result whose call is not open (an earlier batch's, or none) reach
  the provider?
- **Default.** No, as before: `closePending` drops it, since providers reject a result without
  its call. Pi keeps every result (`pi-ai/dist/api/transform-messages.js:189-191`:
  `existingToolResultIds.add(msg.toolCallId); result.push(msg);`). Pairing (row T2) states that
  every result answers an open call, which Pi's output does not guarantee.
- **Flip.** Call `Transcript.closePending` with `keepUnmatched := true`.

## D21. Repeated tool-call ids in one assistant message

- **Question.** If one assistant message has two calls with the same id, should `closePending`
  give them one result each, or one between them?
- **Default.** Pairing (row T2) assumes distinct full ids within each finished assistant
  message. Wire pairing also assumes those ids remain distinct after `ToolCall.wireId`
  takes the part before the first pipe (`Types.lean:313`). Loaded and prepared histories
  must satisfy both assumptions. LeanPi does not check them.
- **Evidence.** `call_x|fc_1` and `call_x|fc_2` both serialize as `call_x` in LeanPi.
  Pi's Chat adapter preserves the item id when normalizing a composite id
  (`pi-ai/dist/api/openai-completions.js:861–886` says “Preserve item-level uniqueness
  when replaying into Chat Completions”). For repeated full ids, one result closes every
  call with that id, and each unanswered call gets a synthetic result, as in Pi
  (`pi-ai/dist/api/transform-messages.js:147–160`).
- **Flip.** Validate full and wire ids on the prepared history before sending it.

## D22. The active branch without a `while` loop

- **Question.** `Session.activeEntries` followed parent links with a `while` loop, which the
  theorems cannot unfold. Rewrite it?
- **Default.** Yes: it follows the links with fuel equal to the number of entries plus one.
  Each id looks up its own entry, whose parent lies in a strictly shorter prefix (row T3).
  `Session.activeEntries_fuel` proves that extra fuel gives the same branch. A build-time check
  compares both versions on `SRC/LEAN/testdata/session-v3.jsonl` from every entry as the leaf.
- **Flip.** Restore the `while` loop (kept as `activeEntriesLoop` for that check).

## D23. Pi's first settings write

- **Question.** When `settings.json` does not exist, Pi computes its new content before it takes
  the lock. Can that lose a LeanPi update?
- **Default.** Yes, and it stays: the fault is in Pi's code, not LeanPi's (rows K3, K6). With no
  stall, LeanPi can take the lock, write the file and release while Pi holds content computed
  from no file; Pi then writes it, and LeanPi's entry is gone.
- **Evidence.** `dist/core/settings-manager.js:156-170`:
  `const fileExists = existsSync(path); if (fileExists) { release = this.acquireLockSyncWithRetry(path); }
  const current = fileExists ? readFileSync(path, "utf-8") : undefined; const next = fn(current);`
  and only then `if (!release) { release = this.acquireLockSyncWithRetry(path); }
  writeFileSync(path, next, "utf-8");`. Pi's trust writer takes the lock before it reads
  (`dist/core/trust-manager.js:194–207`, `withTrustFileLock` then `readTrustFile`), so trust.json has no such window (rows K4, K5).
- **Flip.** Not a LeanPi change. The model's `piLockFirst` switch shows the property holds once
  Pi locks before it reads, as its trust writer does.

## D24. The auth.json lock model, bound to the kernel

- **Question.** With LeanPi's process stepped by `Lock.lockStep`, do the auth.json lock results
  change?
- **Default.** Every verdict stays, and the three teeth runs are now variants of the kernel
  (`skipOwnershipCheck`, `noRenewBeforeCommit`, `noTouch`). The state counts fall a little
  (100,708 to 100,096, 778,889 to 774,782, 881,748 to 877,641): the earlier model took a second
  stat after every first stat, while `acquire` takes it only when the first stat found a stale
  lock. The stall thresholds do not move: with one process late by 8 ticks in total, every
  invariant holds (5,495,363 states before, 5,487,352 now); at 9, LeanPi's lock and data
  invariants fail and freshness holds (7,190,531 before, 7,181,163 now); at 10, freshness fails.
  The earlier clean-clone comparison took 4,195 s at `1e455b6` and 4,217 s on the lifecycle
  branch on the same machine. The final audit records the review rerun.
- **Flip.** Not applicable.

## D25. Attempts in the settings and trust lock model

- **Question.** Production tries `mkdir` up to ten times for a settings or trust lock, and Pi too.
  How many attempts does the model allow?
- **Default.** Two each, as an instance size. Retries take no model time (each waits 20 ms), so a
  process that finds the lock held either gives up or gets it before the clock moves, and more
  attempts add only retries within the same tick.
- **Flip.** Set `attempts := 10` in the `ConfigLock` runs.

## D26. Pi's synchronous lock

- **Question.** Where do the Pi steps of the settings and trust lock model come from?
- **Default.** Pi 1.5.2 pins `proper-lockfile` 4.1.2 (`package.json:60`); its source, bundled
  with the installed Pi, gives `lockSync`: the async `lock` with a synchronous file system
  (`lib/adapter.js:63-79`), defaults `stale: 10000` and `update: stale / 2`
  (`lib/lockfile.js:205-220`), `mkdir`, then on `EEXIST` a stat and, for a stale lock, removal
  without a second stat and one more `mkdir` (`lib/lockfile.js:25-98`). The update timer cannot
  fire while Pi's synchronous section runs, so Pi never renews these locks. Pi retries
  `ELOCKED` up to ten times with a 20 ms busy wait (`settings-manager.js:126-148`,
  `trust-manager.js:116-135`) and releases without a check.
- **Probe.** Each `lockSync` calls `toSyncOptions`, which creates a fresh filesystem wrapper.
  The precision cache is private to that wrapper. The probe therefore calls
  `fs.utimes(file,mtime,mtime,…)` and then `fs.stat(file,…)`. LeanPi can interleave between
  them (Pi bundle `dist/bundle/chunks/chunk-4KSTFUIK.js:3`, modules `proper-lockfile/index.js`,
  `lib/adapter.js` and `lib/mtime-precision.js:20–40`).
- **Flip.** Not applicable.

## D27. What stays in the lock shells

- **Question.** Which parts of `Auth.withLock` and `Settings.withConfigLock` stay outside the lock
  kernel?
- **Default.** The parts that are not lock decisions, in spans that `scripts/fv-check.sh` pins:
  the cancellation check before each `mkdir` and before the first renew (auth.json); the 30 s
  deadline and the doubling sleep between attempts (auth.json), and the 20 ms sleep
  (settings and trust); the test that a settings or trust lock is a directory (`lockTime`), which
  the kernel sees as a lock that is not present; the computation of a lock's age and of the time
  since the last renew; release errors, which auth.json ignores and settings and trust raise.
  The shells require `.runAction` to enter the action or return from a renew, and `.commit`
  before a credential rename or settings/trust write. A caught lost-lock error cannot authorize
  a later commit. Config commits do not renew or recheck ownership.
- **Flip.** Move one of these into `LockConfig` and give it a kernel event.

## D28. Publication of settings and trust writes

- **Question.** Which parts of a settings.json or trust.json write can interleave in the model?
- **Default.** `ConfigLock.Write` publishes the file and its contents in one action. In both
  implementations a lock-free reader can see an empty or partial file. The model omits that
  intermediate state and a second writer interleaving inside the write after a stale takeover.
- **Evidence.** Pi calls `writeFileSync(path, next, "utf-8")` for settings
  (`dist/core/settings-manager.js:156–170`) and calls `writeFileSync` on the trust path
  (`dist/core/trust-manager.js:101–110,194–207`). LeanPi calls `FileIO.writeInPlace`
  (`SRC/LEAN/CODE/LeanPi/Settings.lean:123–129,134–143`). Its shim opens or creates the file, calls
  `ftruncate(fd, 0)`, then loops on `write` (`SRC/LEAN/c/shim.c:244–279`, pinned by checksum).
- **Flip.** Split `Write` into open/create, truncate and byte-write actions and expose the
  intermediate contents to readers and competing writers.


## D29. Queue handoff and session append

- **Question.** What happens if appending an input fails after the kernel hands it to the run?
- **Default.** A drain or continuation transfers its messages to the caller once. If the
  append then fails, LeanPi drops the handed-off message. Queue conservation (L5) ends at
  handoff. It makes no claim about persistence or the run that eventually consumes a message
  left in the queue after an error (L6). In `LifecycleTraces.lean`, `steeringAcrossRuns`
  pins the first run accepting message 7 and settling with `aborted = false` after an error.
  The next run drains message 7 from the steering queue.
- **Evidence.** Pi drains before running the input, `await this.runPromptMessages(queuedSteering,
  { skipInitialSteeringPoll: true });` (`pi-agent-core/dist/agent.js:262–270`). The session
  removes it from the displayed queue on user message start, then calls
  `entryId = this.sessionManager.appendMessage(event.message);` on message end
  (`dist/core/agent-session.js:786–801,813–826`). A failed disk append rolls the session
  entry back with `this.fileEntries.pop();` and `this.leafId = previousLeafId;` before
  rethrowing (`dist/core/session-manager.js:816–830`). Neither path requeues the input.
  Pi's agent can still hold it in memory (`pi-agent-core/dist/agent.js:407–410`,
  `this._state.messages.push(event.message);`).
- **Flip.** Restore the unappended input to its queue on failure and extend conservation
  through the append.

## D30. The stall budget for any number of processes

- **Question.** Phase 2 lets one process per run be late, for at most `MaxPause` ticks in total.
  What bounds stalls when the number of processes is not fixed?
- **Default.** A budget per hold. A hold runs from a successful `mkdir` through the end of its
  release, including after its lock was replaced. Each hold may be late by at most `MaxPause`
  ticks in total. In the settings and trust model each tick charges every holder one tick, and
  the clock stops once a holder has used its budget. A second budget covers the window between a
  stat that finds a lock and the clock read that judges it (Pi: `fs.stat` then `isLockStale`,
  `chunk-4KSTFUIK.js:3`; LeanPi: `lockTime` then `nowMs`, `Settings.lean:62-66`): each tick charges
  every process in such a window one tick, at most `MaxGap` per window, and the age it saw grows
  by one. A stat that finds no lock reads no clock (Pi retries `mkdir` on `ENOENT`; LeanPi reports
  `.statResult false 0`, `Settings.lean:67`) and opens no window. A process neither in a hold nor
  in a window may be late without limit. The clock moves only while every charged process has
  budget left. K9 assumes `MaxPause + MaxGap ≤ 10`: the age a clock read judges is at most the
  holder's late ticks plus the window's.
  The auth.json model charges a holder only while it is overdue, so a LeanPi refresher polling on
  time holds its lock across ticks at zero stall (D38); K10 assumes `MaxPause + MaxGap ≤ 8`.
- **Evidence.** "One staller per run" (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean:210-220`,
  `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean:189-192`) says nothing about a run with more processes. In the
  settings and trust model each tick charges every holder, so a held lock's age never exceeds
  its holder's late ticks (`ConfigLockAll`, clause `age_late`).
  The bound is sharp in the new model: `ConfigLockKernel` replays ten ticks at `MaxPause = 10`,
  rejects the eleventh, and at 11 replays a takeover that breaks ownership and data. Row K7
  keeps phase 2's 10/11 pins under phase 2's scheduler.
- **Evidence for the window.** Without its budget the settings lock fails with no hold late: Pi
  stats LeanPi's lock, LeanPi releases, 11 ticks pass, LeanPi takes a new lock, and Pi judges the
  age it saw plus the 11 ticks stale and removes the new lock without a second stat; LeanPi then
  commits without its lock (`ConfigLockKernel`, replay `gapTakeover`, `MaxPause = 0`,
  `MaxGap = 11`). At `MaxGap = 10` the eleventh tick in the window is not enabled.
- **Flip.** Make `late` one shared counter that every late process charges; or drop the window
  budget and assume each clock read in the tick of its stat (`MaxGap = 0`).

## D31. One theorem for every reachable state of a Veil model

- **Question.** `#check_invariants` proves one verification condition per action and clause.
  How do they become one theorem about every reachable state?
- **Default.** `#updr certify` with every clause declared, then `#gen_theorems`, which gives
  `ic3_safe` through `RelationalTransitionSystem.invariant_of_inductive`, where `#updr` can pose
  its queries. Otherwise compose the conditions that `#gen_theorems` adds: `vc_step` turns each
  one into a step of the action's transition, and `invariant_of_inductive` gives the theorem
  (`ConfigLockAll.reachable_invariants`). Its `#print axioms` is pinned.
- **Evidence.** On a three-action spike model, `#updr certify` gave `ic3_safe` with
  `[propext, Classical.choice, Quot.sound]`. On `ConfigLockAll` it stops at once: "cannot
  translate fun a₁ => decide (f✝¹⁷ a₁), SMT-LIB does not support lambdas": an assignment of one
  relation from another becomes a lambda.
- **Flip.** Remove the relation-to-relation assignments so that `#updr certify` can pose its
  queries, and use `ic3_safe`.

## D32. Goals proved by hand in the settings and trust model

- **Question.** What if Veil cannot rebuild cvc5's answer for a verification condition as a
  proof?
- **Default.** Prove it with `prove_veil_invariant_goal`. Two of the 374 conditions of
  `ConfigLockAll` are proved this way: `Tick` keeps `late_bound` and `age_late`. The clauses at
  the initial state are proved from the state the initializer writes.
- **Evidence.** For the two `Tick` goals, rebuilding fails with "Tactic `assumption` failed" on
  the pointwise update `late P := if holding P then late P + 1 else late P`. Instantiating the
  initializer's condition theorems exceeds 4,000,000 heartbeats in `whnf`; its weakest
  precondition assigns all 20 fields. `#check_invariants` takes about 30 s with two goals proved
  by hand; the default switches to a plain Lean proof only past 15 minutes or 20 such goals.
- **Flip.** Delete a hand proof once Veil rebuilds the goal.

## D33. The kernel's private helpers in proofs

- **Question.** `lockStep` calls the private `retry` and `resume`. How do proofs in other files
  reason about them?
- **Default.** `LockTheorems.lockStep_view` proves `lockStep` equal to `stepView`, the same step
  written over the client's three fields. It reaches the helpers with `conv => whnf` and folds
  the resulting `if` back with `rec_decide`. The K8 theorems and the refinement proofs reason
  through `stepView` only.
- **Evidence.** `open private … from` comes from Batteries, which `SRC/LEAN/CODE/LeanPi/` does not import;
  the proof uses the step view so it needs no access to the private helpers. `lockStep_view`
  takes about 3 s.
- **Flip.** Make `retry` and `resume` public and add them to the `LockClient` minters in
  `SRC/LEAN/PROOF/LeanPiProofs/Code/ConstructorAudit.lean`.

## D34. What the settings and trust model abstracts

- **Question.** Which parts of LeanPi's lock client and of Pi's retries does `ConfigLockAll`
  keep?
- **Default.** No client state and no attempt counts: a LeanPi or Pi process may give up at any
  retry (the `quit` argument of `Mkdir`, `Stat1`, `Stat2` and `RmStale`). `ConfigLockKernel`
  keeps them: each LeanPi process steps its own `LockClient`, and each Pi process counts its
  attempts. `refines` maps every step of that system to one step of the model, so `safe`
  holds for any attempt limit, and `safe_production` states it for production's ten. D25's
  two-attempt instance size applies only to `ConfigLock`.
- **Evidence.** `ConfigLockKernel.refines` and `ConfigLockKernel.kstep_production`
  (`kstep pr = lockStep .real .config` when `pr.attempts = 10`).
- **Flip.** Give the model attempt counters.

## D35. How many processes the kernel-bound system has

- **Question.** The model `ConfigLockAll` holds for every type of processes. What does "any
  number of processes" mean for `ConfigLockKernel`?
- **Default.** Any finite number. `Params.procs` lists every process (the hypothesis `hall` of
  `safe`), because the clock's check and the data check quantify over processes and `step`
  must run for the replays.
- **Flip.** Make the system's step a relation that quantifies over all processes.

## D36. Where TLC runs

- **Question.** Can TLC run in the sandbox, without a JDK in the image?
- **Default.** Yes, from a scratch directory outside the repository: Debian's OpenJDK 21 runtime
  package (`openjdk-21-jre-headless_21.0.13.1+2-1~deb13u1_arm64.deb`, SHA-256
  `b79d25b759d3b15f588089439f7dd29b4e3cbd244aba567c35aed645218a7d83`) unpacked with
  `dpkg-deb -x`, and `tla2tools.jar` from the TLA+ VS Code extension 2026.11.280056
  (TLC 2026.11.28.004411, SHA-256
  `df7cef5d37bcca879817424c001696e07fd094d68a72690449af3045fd972469`). `scripts/fv-check.sh`
  needs no Java.
- **Evidence.** `java` is not on the sandbox's `PATH`. The unpacked runtime runs TLC on a
  four-state check ("Model checking completed. No error has been found.").
- **Flip.** Install a JDK in the image and point the TLC script at it.

## D37. Options that weaken a specification's checks

- **Question.** Besides `veil.smt.trust true`, which options can make a check pass without a
  proof?
- **Default.** `SRC/LEAN/PROOF/LeanPiProofs/Audit/CheckSmtTrust.lean` also rejects `veil.synthesizer.trust` set to
  anything but `false` (the invariant search taking solver answers on faith) and
  `veil.violationIsError` set to anything but `true` (a failed verification condition reported
  as information, which does not fail the build).
- **Evidence.** A scratch spec with `set_option veil.synthesizer.trust true` and one with
  `set_option veil.violationIsError false in` are each rejected; one setting both to their
  defaults passes. `Veil/Frontend/DSL/Module/Elaborators/Verification.lean:246-252` logs failed
  conditions as an error only while `veil.violationIsError` is `true`.
- **Flip.** Delete the `weakening` check.

## D38. The auth.json model for any number of processes

- **Question.** How does the auth.json lock become one theorem for any number of processes, and
  what does that theorem assume?
- **Default.** `AuthLockAll` keeps `AuthLock`'s steps, with `type proc` and an immutable role per
  process. Time is a set of timestamps (`now`, the lock's `mtimeAt`, LeanPi's last sample, a
  request's start, Pi's last mtime update), so an age is a difference.
  - Stalls are charged per hold and per stat window (D30). In this model a tick charges only the
    holders that are overdue: a process at an instant step, a Pi timer that is due, and a request
    past 15 s or a LeanPi request whose poll is not yet taken in this tick. A LeanPi refresher that
    polls on time is not late while it waits for its response, at any stall. A tick also charges
    every process between a stat that found a lock and its clock read (`Clock1`), at most `MaxGap`
    per window; a stat that finds no lock reads no clock (Pi retries `mkdir` on `ENOENT`; LeanPi
    reports `.statResult false 0`, `SRC/LEAN/CODE/LeanPi/Auth.lean:457`) and is not charged. The
    assumption `stall_bound` is `MaxPause + MaxGap ≤ 8`: LeanPi touches its lock once 2 s have
    passed since its last sample, so the age a clock read judges is at most
    `MaxPause + 2 + MaxGap` s, within Pi's sync stale threshold and both async ones:
    `MaxPause + 2 + MaxGap ≤ 10 ≤ 30`.
  - The assumption `no_pi_refresher` leaves Pi's refresher out. Row K11 covers it.
  - The lock path starts with no lock, and every lock at it has an active holder (`lock_held`).
    So K10 shows that no stale takeover is reachable under its scheduler (`dead_paths`,
    `not_stale`, in `safe`'s conclusion); it says nothing about which lock a stale takeover
    removes. A lock left by a process that died is outside the model.
  - `auth.json` exists at the start and holds both modelled providers' entries. Pi writes `{}`
    without the lock when the file is missing
    (`ensureFileExists`, `dist/core/auth-storage.js:40-43`, called at 63-65 and 126-127), as
    LeanPi's `storeOAuth` creates it first (`ensureAuthFile`, `SRC/LEAN/CODE/LeanPi/Auth.lean:657`).
  - Providers are disjoint: LeanPi refreshers refresh provider A, Pi writers write provider B
    only. Pi's `modify` and `delete` reach any provider (`auth-storage.js:386-413`).
  - Token versions: a refresh reads version `v` and stores `v + 1`, and the server spends `v`'s
    refresh token (`spent`). `no_refresh_reuse` is about these modelled versions. For real
    tokens it also needs the server to rotate the refresh token on each refresh: LeanPi stores
    whatever nonempty refresh token it gets back (`SRC/LEAN/CODE/LeanPi/OAuth.lean:152-158`). A successful
    spend is published before unlock: a lost response and a failed byte check of LeanPi's
    staged file are not modelled, as in `AuthLock`.
  - Pi's probe: a sync adapter is new for each `lockSync` call (`createSyncFs`), so it probes
    every lock. An async adapter caches the mtime precision after its first successful probe,
    and its later acquisitions only stat the new lock (`mtime-precision`'s `probe`,
    `dist/bundle/chunks/chunk-4KSTFUIK.js:3`): the relation `cached`. Each Pi process starts with
    a cold adapter. In Pi a locked read (`reloadFromStorageAsync`, `auth-storage.js:330-337`) can
    warm it first, so a process's first write or refresh may already take the stat-only path,
    which the model allows only from its second acquisition.
  - A Pi process starts its next operation only after its update timer's stat and `utimes`
    finished (`Start` requires `tpc p = TOff`). In the bundle the timer's `utimes` runs before
    it checks `released` (`chunk-4KSTFUIK.js:3`, `updateLock`), so a timer pending at release
    can change the next lock's mtime. K10 is unaffected: no timer fires within a hold
    (`no_utimes`). K11 inherits the restriction (D39).
  - `Start` clears a process's ownership, loss and compromise flags for its new operation.
  - Seven `Tick` conditions are proved by hand, as in D32: `late_bound`, `age_pi`, `age_lean`,
    `sample_lag`, `touched_lag`, `poll_fresh` and `timer_hold`.
  - The kernel-bound system `AuthLockKernel.step` is a plain Lean function with one step per
    model action. LeanPi's verify and the `rename` it guards, a stat, the clock read that judges
    it and the `rmdir`, and Pi's timer stat and its `utimes` stay separate steps.
    `AuthLockKernel.refines` holds for `LockVariant.real`: it reads each kernel effect off
    `stepView` (D33). The coupling `Coupled` (each LeanPi client's phase and commit flag match its
    program counter) holds for every variant.
- **Evidence.** `AuthLockAll.reachable_invariants` and `AuthLockKernel.safe_production`, each
  pinned with the three standard axioms. Replays on the same system: at `MaxPause = 9`,
  `nineTicks` breaks LeanPi's ownership and freshness without Pi's refresher (row K11); with 11
  ticks between the starting Pi's stat and its clock read, `gapRemoves` has the starting Pi remove
  a lock taken after its stat and LeanPi commit without its lock, with no hold late, which
  `MaxGap = 8` does not allow; a Pi writer taking the lock twice takes the cached path the second
  time, recording the mtime without rewriting it. The `noTouch` replay shows a spend that is
  never stored being spent again; production cannot run its schedule.
- **Flip.** Model a lost response or a failed byte check: a spend that is not published.

## D39. LeanPi next to Pi's refresher

- **Question.** Do LeanPi's ownership and freshness hold when Pi's refresher or a second LeanPi
  refresher runs too?
- **Default.** No. Row K11 is failing, with a theorem that states when freshness holds. LeanPi
  stays unchanged.
- **Evidence.**
  - Pi's lock client has no owner token. In `proper-lockfile` 4.1.2 as bundled with Pi
    (`dist/bundle/chunks/chunk-4KSTFUIK.js:3`, minified on one line), `acquireLock` creates the
    lock with `options.fs.mkdir(lockfilePath, …)` and removes a stale lock with `removeLock`;
    `updateLock` compares only `lock2.mtime.getTime()===stat.mtime.getTime()`; `unlock` deletes
    its record and calls `removeLock`, which is `options.fs.rmdir(getLockFile(file,options), …)`
    with no check of whose lock is at the path. Only `setLockAsCompromised` deletes the record
    first, so that the release leaves the path alone. Its update timer fires after
    `max(stale/2, 1000)` ms, 15 s for Pi's 30 s auth lock (`dist/core/auth-storage.js:82-123`),
    and `withLockAsync` releases in its `finally` and ignores unlock errors
    (`auth-storage.js:124-162`).
  - So when a starting Pi (10 s stale threshold) takes over Pi's refresher's lock, the
    refresher's release within 15 s removes whatever lock is at the path, LeanPi's included.
    LeanPi's verify compares the recorded mtime only, so it can pass on another process's lock.
    The K11 replays show this with two LeanPi refreshers and with two Pi refreshers, at zero
    stall, and without Pi's refresher at 9 ticks late.
  - `fresh_of_conditions_production` names the three ways a LeanPi process loses track of its
    lock while its checks pass: it records a lock that it did not create or verify
    (`contBroken`), a verify passes on another lock whose mtime matches (`crossMatch`), or it
    renames in a later tick than its last verify (`lateRename`). The ghost lock generations
    (`gen`, `lockGen`, `myGen`, `recGen`, `verGen`) stand for the identity of the directory at
    the path, which an mtime does not capture.
  - K11's system has K10's stat window and cached probe; its theorem holds for any `MaxGap`. It
    inherits K10's restriction that a Pi process starts its next operation only after its update
    timer finished (D38): a timer whose `utimes` lands on a later lock is not replayed.
- **Possible fix, not made.** An owner token inside the lock directory: LeanPi creates a file with
  a random name in its lock after `mkdir`, checks it at each verify and before its release, and
  removes it before its `rmdir`. Pi's `rmdir` of a non-empty directory then fails with
  `ENOTEMPTY`, which `withLockAsync` ignores, so Pi's release no longer removes LeanPi's lock.
  The same failure would stop Pi from removing a stale LeanPi lock left by a crash, so the fix
  needs its own design and proof.
- **Flip.** Adopt a fix in LeanPi, then prove K11's freshness without the three conditions.

## D40. How TLC checks the settings and trust runs

- **Question.** How is the TLA+ model `tla/ConfigLock.tla` compared with Veil's settings and
  trust runs, and what does agreement show?
- **Default.** One record variable `s` whose fields are the fields of `ConfigLock`'s state, and
  one TLA+ action per Veil action, in the same order and with the same sequential updates.
  LeanPi's client is `stepView` with `LockConfig.config` (D33), written for the events the model
  sends. `scripts/tlc-check.sh` reads every `#model_check` run of `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean`
  and `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockTen.lean` with its pinned message, runs TLC with the same
  constants, and requires: for a run with no violation, no error and the same number of distinct
  states; for a failing run, a first reported violation of one of the properties Veil names, and
  a violation of each of them when TLC checks it alone. Veil stops at its first violating state,
  so a failing run's state count is not compared, and the property check goes one way: a property
  that only TLC would violate, in a state Veil does not reach, is not detected. Deadlocks follow Veil's policy (`termination [quiet]`): TLC's
  own deadlock check is off, and the invariant `quiet_at_deadlock` requires a state with no
  successor to be quiet. No symmetry or view reduction is used. The script reads exactly one run
  per `#model_check` and fails on any command or pinned message it cannot pair. It reads the runs
  with Lean's parser (`SRC/LEAN/PROOF/LeanPiProofs/Audit/ReadModelChecks.lean`, no elaboration): comments and string
  literals are not live commands, so a run inside one fails the count, and each pinned message
  must belong to a `#guard_msgs ... in` that wraps the `#model_check` directly. It pins
  `SRC/LEAN/CODE/LeanPi/Lock.lean`, both Veil files, `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/LockModel.lean` (which gives the Veil runs
  `configStep`) and the TLA+ file by checksum. `lake build LeanPiSpec` checks each pinned message
  against Veil (`#guard_msgs`); the script checks the same messages against TLC. It is not part of
  `scripts/fv-check.sh`: it needs Java and TLC (D36).
- **Evidence.** All 31 runs agree: 122 states at zero stall, 7287 at 10 ticks with two attempts,
  28047 at 10 ticks with ten attempts, and in every failing run a TLC violation of each property
  Veil names.
  A second checker, with its own state representation and hashing, finding the same counts is
  evidence that the Veil runs explore what they report, within D13's collision bounds. It is not
  a proof that the two models are the same.
- **Flip.** Generate the TLA+ model from the Veil model, or drop the cross-check.

## D41. Where the ten-attempt run lives

- **Question.** The settings and trust runs give each client two attempts (D25). Where does a
  run at production's ten attempts go, with `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean` unchanged?
- **Default.** In `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockTen.lean`, a verbatim copy of `ConfigLock`'s model under
  the module name `ConfigLockTen`, with one run: settings present, a 10-tick stall,
  `attempts := 10`. That counts LeanPi's `mkdir` calls and Pi's outer `lockSync` attempts
  (`acquireLockSyncWithRetry`, `dist/core/settings-manager.js:126-149`;
  `acquireTrustLockSync`, `dist/core/trust-manager.js:112-140`), as production's two limits do.
  One Pi attempt may call `mkdir` a second time, after a stat that finds no lock or after a stale
  removal (`Mkdir0`).
  A `#guard` compares the text from the `veil module` line to `#gen_spec` in both files, and the
  file imports `ConfigLock` so that Lake rebuilds it, and runs the guard, when `ConfigLock.lean`
  changes. This follows `SRC/LEAN/SPEC/LeanPiSpec/SECONDARY_SPECS/Slow/AuthLockThreshold.lean`.
- **Evidence.** `#model_check` runs only inside its module's block ("You cannot #model_check
  outside of a Veil module!"). A file that imports `ConfigLock` and opens
  `veil module ConfigLock` again gets an empty module ("The specification of module ConfigLock
  has not been finalized"). Running a module's checks from another file takes `#gen_executable`
  and `#mc_config`, which build a compiled checker.
- **Flip.** Move the run into `ConfigLock.lean` and delete the copy.

## D42. What fv-check checks of stage D's replays

- **Question.** `fv-check.sh` builds only `LeanPi`, and `tests/run.sh` runs it on macOS. How does
  it catch a stage-D replay that was weakened, when the replays run only in
  `lake build LeanPiSpec`?
- **Default.** `STAGE_D_PINS` pins each registered stage-D tag by checksum of source that
  `SRC/LEAN/PROOF/LeanPiProofs/Audit/CheckStageD.lean` delimits with Lean's own parser, as `SRC/LEAN/PROOF/LeanPiProofs/Audit/CheckMutants.lean`
  reads mutant guards: from the end of the previous registered stage-D command in the file (the
  definitions a replay uses, such as its schedule) through the end of the tagged command, which
  must be a `#guard`, `#guard_msgs` or `#model_check` command standing on its own. A
  continuation such as `|| true`, after a blank line or a comment, is part of the parsed command;
  an enclosing command such as `#guard_msgs (drop all) in` before the tag fails the check; a
  `-- ledger:` comment that is not a registered tag is not a boundary. The script parses without
  elaborating, like `SRC/LEAN/PROOF/LeanPiProofs/Audit/CheckSmtTrust.lean`, which already loads Veil. fv-check does not
  build `LeanPiSpec`: that would run `ConfigLockAll`'s 374 solver checks and build the stage-D
  modules in every `tests/run.sh` run. The system the replays run (`step`) and the theorems are
  checked by `lake build LeanPiProofs` in the Lake project.
- **Evidence.** Each of these edits fails fv-check: removing `.clock1 2` from `gapTakeover`;
  continuing the K9 mutant's `#guard` after a blank line with `|| true`; the same after a
  `-- ledger: separator` comment below the K8 mutant; `#guard_msgs (drop all) in` before the K9
  verdict's tag; `#guard_msgs (drop all) in` before the K11 passing tag; `-- ledger: ignored`
  and `|| true` after the K11 mutant. A script outside the repository applies each edit to a
  scratch clone and expects the failure.
- **Flip.** Add `lake build +PROOF.LeanPiProofs.Models.ConfigLockKernel` to `check_build`.
