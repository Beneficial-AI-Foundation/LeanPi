import VersoManual
import VersoBlueprint
import CODE.LeanPi.Transcript
import PROOF.LeanPiProofs.Code.TranscriptTheorems
import CODE.LeanPi.Session
import LeanPiDocs.Code
import LeanPiDocs.Diagrams

open Verso.Genre
open Verso.Genre.Manual
open Informal
open LeanPiDocs

#doc (Manual) "Conversation history pairing and the session tree" =>

Each model reply in `Agent.runMessages` draws its prompt history from two pure data transformations.
`Session` maintains an append-only tree of JSONL entries and projects the active branch across compactions and context edits.
`Transcript.closePending` prepares the resulting message list so that, when finished assistant replies have distinct full and wire tool-call IDs, every tool call sent to a provider has a matching tool result.

# Tool-call pairing before provider requests (T1, T2)

Model providers reject a conversation history if an assistant tool call lacks a result before the next non-result message, or if a tool result refers to no open call.
Before every `reply` call, `Agent.runMessages` passes the current timestamp and history through `LeanPi.Transcript.closePending`.

::::definition "transcript_close_pending" (lean := "LeanPi.Transcript.Pairing.close, LeanPi.Transcript.Pairing.next, LeanPi.Transcript.closePending")
:::LeanPiDocs.pair LeanPi.Transcript.Pairing.close -docstrings -comments
`Pairing.close now st` closes every call still in `st.pending` by appending a synthetic error `toolResult` stamped with `now`, followed by any held system messages in `st.held`.
:::
:::LeanPiDocs.pair LeanPi.Transcript.Pairing.next -docstrings -comments
`Pairing.next now keepUnmatched st message` handles each incoming message:

- a tool result matching an open call in `st.pending` is kept and removes every pending call with that ID (a single call when IDs are distinct);
- a tool result answering no open call is dropped under the default `keepUnmatched := false`;
- a system message arriving while calls are open is held in `st.held` and emitted after their results;
- an unfinished assistant message (`.error`, `.aborted`, or `.deferred`) closes earlier open calls and is dropped with its own calls;
- any other message closes earlier open calls and is appended (opening its own `toolCalls` if it is a finished assistant reply).
:::
:::LeanPiDocs.pair LeanPi.Transcript.closePending -docstrings -comments
`closePending now messages` folds `Pairing.next` over `messages` and, under the default `closeTrailing := true`, finishes with `Pairing.close now` so no open calls remain at the end.
:::
::::

Earlier LeanPi omitted the trailing close (`closeTrailing := false`), leaving open calls in the final assistant reply when no later user message followed.
Row T1 pins that fix on `trailing = #[say "go", asks ["x", "y"], answer "x"]` (`SRC/LEAN/PROOF/LeanPiProofs/Code/TranscriptTheorems.lean:246-258`, D19).
Row T2 proves pairing for every history whose finished assistant replies have distinct tool-call IDs, and proves preservation of non-result messages other than unfinished assistant replies for all histories.

::::definition "transcript_open_after" (lean := "LeanPi.Transcript.openAfter")
:::LeanPiDocs.pair LeanPi.Transcript.openAfter -docstrings -comments
`openAfter o messages` tracks the list `o` of tool-call IDs still awaiting results as it reads `messages`.
It returns `none` if a tool result does not match any ID in `o`, or if any non-result message arrives while `o` is non-empty.
:::
::::

::::definition "transcript_paired" (lean := "LeanPi.Transcript.Paired") (uses := "transcript_open_after")
:::LeanPiDocs.pair LeanPi.Transcript.Paired -docstrings -comments
A message list `messages` satisfies `Paired` when `openAfter [] messages = some []`: every tool result answers an open call of the latest assistant reply, every open call is answered before the next non-result message, and no call remains open at the end.
:::
::::

::::definition "transcript_distinct_calls" (lean := "LeanPi.Transcript.DistinctCalls")
:::LeanPiDocs.pair LeanPi.Transcript.DistinctCalls -docstrings -comments
`DistinctCalls message` states the precondition for pairing: whenever `message` is a finished assistant reply (`unfinished a = false`), its list of tool-call IDs has no duplicates (`Nodup`).
:::
::::

::::theorem "thm_close_pending_paired" (lean := "LeanPi.Transcript.closePending_paired") (uses := "transcript_close_pending, transcript_paired, transcript_distinct_calls")
:::LeanPiDocs.pair LeanPi.Transcript.closePending_paired (part := "signature") -docstrings -comments
For every timestamp `now : Nat` and message array `messages : Array Message`, if every message `m ∈ messages.toList` satisfies `DistinctCalls m`, then `(closePending now messages).toList` satisfies `Paired`.
:::
::::

::::proof "thm_close_pending_paired"
Inducts over `messages.toList` preserving the fold invariant `Pairing.Ok st`: `openAfter [] st.history.toList = some (st.pending.map (·.id))`, `st.pending` has distinct IDs, and `st.held` contains only `.system` messages (`Pairing.next_ok`).
Applying `Pairing.close_paired` at the end emits synthetic results for the remaining open calls (`openAfter_missing`) and then appends the held system messages (`openAfter_system`).
::::

::::definition "transcript_kept" (lean := "LeanPi.Transcript.kept")
:::LeanPiDocs.pair LeanPi.Transcript.kept -docstrings -comments
`kept` identifies every non-result message that `closePending` must preserve: every message except `.toolResult` entries and unfinished assistant replies (`.error`, `.aborted`, or `.deferred`).
:::
::::

::::theorem "thm_close_pending_kept" (lean := "LeanPi.Transcript.closePending_kept") (uses := "transcript_close_pending, transcript_kept")
:::LeanPiDocs.pair LeanPi.Transcript.closePending_kept (part := "signature") -docstrings -comments
For every timestamp `now : Nat` and message array `messages : Array Message` (with no distinctness hypothesis), removing `.toolResult` entries from `(closePending now messages).toList` yields `messages.toList.filter kept` in the exact input order.
:::
::::

::::proof "thm_close_pending_kept"
Inducts over `messages.toList` tracking that `st.history.toList.filter (!isResult ·) ++ st.held.toList` equals the filtered prefix of processed messages and that `st.held` contains only `.system` messages.
Synthetic results emitted by `Pairing.close` are all tool results (`missing_results`), so filtering them out leaves the non-result order intact.
::::

Both theorems are pinned to `[propext, Classical.choice, Quot.sound]` in `SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean`.
Three boundaries sit outside T2: dropping unmatched tool results differs on purpose from Pi (which keeps them, D20); `closePending_paired` assumes distinct full `call.id` strings, while distinctness after provider wire truncation (`ToolCall.wireId` strips after `|` in `SRC/LEAN/CODE/LeanPi/Types.lean:313-314`, D21) is an unvalidated adapter assumption; and provider JSON serialization is outside T2.

# Session tree well-formedness and active branch (T3)

LeanPi stores conversations in Pi's JSONL tree format (`~/.pi/agent/sessions/.../*.jsonl`).
Each entry carries an `id` and an optional `parentId`, allowing `/tree` navigation and branching without rewriting prior lines.
`SRC/LEAN/CODE/LeanPi/Session.lean` validates every entry on insertion and walks parent links from `session.leaf` to the root using explicit fuel so the recursion terminates structurally (D22).

::::definition "session_insert"
:::LeanPiDocs.rangePair "LeanPi.Session.insert" (path := "SRC/LEAN/CODE/LeanPi/Session.lean") (startLine := 53) (endLine := 63) (hash := "5064323b540ea00a")
Private `insert session entry` accepts `entry` only when its `id` is a non-empty string absent from `session.byId`, its optional `parentId` (under the default `checkParent := true`) is already present in `session.byId`, and its `type` and `timestamp` fields are strings.
On success, it appends `entry` to `session.entries`, inserts `id ↦ entry` into `session.byId`, and advances `session.leaf` to `some id`.
:::
::::

::::definition "session_active_entries" (lean := "LeanPi.Session.activeEntries")
:::LeanPiDocs.pair LeanPi.Session.activeEntries -docstrings -comments
`activeEntries session` calls private `ancestors` starting at `session.leaf` with fuel `session.entries.size + 1`, prepending each visited entry onto the accumulator to return the active branch from root to leaf.
:::
::::

::::definition "session_ordered" (lean := "LeanPi.Session.Ordered")
:::LeanPiDocs.pair LeanPi.Session.Ordered -docstrings -comments
`Ordered entries` holds when entry IDs are non-empty and pairwise distinct and every entry's `parentId` (when `some p`) appears among the IDs of strictly earlier entries in `entries`.
:::
::::

::::definition "session_well_formed" (lean := "LeanPi.Session.WellFormed") (uses := "session_ordered")
:::LeanPiDocs.pair LeanPi.Session.WellFormed -docstrings -comments
A session `State` is `WellFormed` when `session.entries.toList` is `Ordered` and `session.byId[id]? = some entry` holds if and only if `entry ∈ session.entries.toList` and `idOf entry = some id`.
:::
::::

::::theorem "thm_insert_well_formed" (lean := "LeanPi.Session.insert_wellFormed") (uses := "session_insert, session_well_formed")
:::LeanPiDocs.pair LeanPi.Session.insert_wellFormed (part := "signature") -docstrings -comments
If `session` is `WellFormed` and `insert session entry = .ok next` (with default `checkParent := true`), then `next` is `WellFormed`.
:::
::::

::::proof "thm_insert_well_formed"
Unfolds `insert` and splits on each validation check.
Because `session.byId` indexes `entries` exactly (`WellFormed.contains`), rejecting a duplicate `id` ensures `id ∉ entries.filterMap idOf` and accepting `parent` ensures `parent ∈ entries.filterMap idOf`, extending `Ordered` by `.snoc` and preserving the `byId` bijection on both `key = id` and `key ≠ id`.
::::

::::theorem "thm_active_entries_fuel" (lean := "LeanPi.Session.activeEntries_fuel") (uses := "session_active_entries, session_well_formed")
:::LeanPiDocs.pair LeanPi.Session.activeEntries_fuel (part := "signature") -docstrings -comments
For every `WellFormed` session and every `extra : Nat`, running `ancestors` with `session.entries.size + 1 + extra` steps of fuel produces the exact same list as `activeEntries session`.
:::
::::

::::proof "thm_active_entries_fuel"
Because every parent lies in a strictly shorter prefix of `Ordered`, `Ordered.ancestors_eq` proves by induction on `Ordered` that any two fuel budgets strictly greater than `entries.length` produce identical chains from any present ID.
::::

Both theorems are pinned to `[propext, Classical.choice, Quot.sound]`.
The earlier `while`-loop implementation (`activeEntriesLoop`) is compared against `activeEntries` on every leaf of `SRC/LEAN/testdata/session-v3.jsonl` via `#guard` (`SRC/LEAN/CODE/LeanPi/Session.lean:560-566`); that is a fixture check, not a universal equivalence theorem.
JSON field decoding and disk persistence sit outside T3.

# Compaction projection and context edits (T4, R5)

When a conversation grows long, LeanPi appends a `compaction` entry whose `firstKeptEntryId` names the earliest earlier entry to keep alongside the summary.
Projection can also read Pi's self-anchored compactions, where `firstKeptEntryId` is the compaction entry's own ID.
Candidate race R5 asked whether an RPC `compact` command that reads a snapshot, summarizes over the network, and appends the compaction entry could lose a `bashExecution` record appended while the summary ran.

Two pieces answer R5.
First, inspected, checksum-pinned `IO` code (`SRC/LEAN/CODE/LeanPi/RpcSession.lean:59-64, 237`, `SRC/LEAN/CODE/LeanPi/InteractiveCompaction.lean:163`, D7) appends the compaction entry onto the live session under the session mutex, so any intervening record `b1` sits *before* the compaction entry on disk.
Second, the pure theorem `projectEntries_split` proves that on a branch satisfying its hypotheses with `b1` between `firstKeptEntryId` and the compaction, projection retains `b1` because `b1` satisfies `eligible`.

:::LeanPiDocs.compactionSliceDiagram
:::

The boxes below use two private JSON helpers in `SRC/LEAN/CODE/LeanPi/Session.lean`: `str e k` reads string field `k` from JSON object `e` and returns `""` if the field is missing or not a string; `editsOf entries` collects every `context_edit` entry in `entries` into a map from `targetId` to its `replacement` JSON value (where `some .null` marks an entry for removal).

::::definition "session_eligible" (lean := "LeanPi.Session.eligible")
:::LeanPiDocs.pair LeanPi.Session.eligible -docstrings -comments
An entry before the last compaction is `eligible` when its message role is not `"system"` and its entry type is not `"compaction"`.
:::
::::

::::definition "session_project_entries" (lean := "LeanPi.Session.projectEntries") (uses := "session_eligible")
:::LeanPiDocs.pair LeanPi.Session.projectEntries -docstrings -comments
`projectEntries entries` returns `entries` unchanged if no entry has `"type" == "compaction"`.
Otherwise it finds the last compaction `compact`, takes the eligible entries from its `firstKeptEntryId` up to `compact`, and returns `compact :: (kept ++ post)`.
:::
::::

::::theorem "thm_project_entries_split" (lean := "LeanPi.Session.projectEntries_split") (uses := "session_project_entries")
:::LeanPiDocs.pair LeanPi.Session.projectEntries_split (part := "signature") -docstrings -comments
Let an active branch decompose as `pre ++ first :: kept ++ compaction :: post`, where `compaction` has type `"compaction"`, no entry in `post` has type `"compaction"`, `compaction`'s `firstKeptEntryId` equals `first`'s ID, no entry in `pre` shares `first`'s ID, and no entry in `pre ++ first :: kept` shares `compaction`'s ID.
Then `projectEntries (pre ++ first :: kept ++ compaction :: post) = compaction :: ((first :: kept).filter eligible ++ post)`.
:::
::::

::::proof "thm_project_entries_split"
Because `post` contains no compaction, `reverse.find?` picks `compaction`; `hid` ensures `takeWhile` stops at `compaction` yielding `pre ++ first :: kept`; and `hpre` with `hfirst` ensures `dropWhile` stops at `first` yielding `first :: kept`.
::::

::::theorem "thm_project_entries_no_anchor" (lean := "LeanPi.Session.projectEntries_noAnchor") (uses := "session_project_entries")
:::LeanPiDocs.pair LeanPi.Session.projectEntries_noAnchor (part := "signature") -docstrings -comments
When a branch decomposes as `pre ++ c :: post` where `c` is the last compaction and no entry in `pre` has `c`'s ID or `c`'s `firstKeptEntryId` (including when Pi sets `firstKeptEntryId` to `c`'s own ID), `projectEntries (pre ++ c :: post) = c :: post`.
:::
::::

::::proof "thm_project_entries_no_anchor"
`reverse.find?` picks `c`, `takeWhile` yields `pre`, and `absent` makes `dropWhile` drop all of `pre`, leaving `c :: post`.
::::

::::theorem "thm_visible_entries_split" (lean := "LeanPi.Session.visibleEntries_split") (uses := "thm_project_entries_split")
:::LeanPiDocs.pair LeanPi.Session.visibleEntries_split (part := "signature") -docstrings -comments
Under the same hypotheses as `projectEntries_split`, `visibleEntries (pre ++ first :: kept ++ compaction :: post)` equals the projected list `entries := compaction :: ((first :: kept).filter eligible ++ post)` with every entry removed whose ID maps to `some .null` in `editsOf entries`.
This follows directly by unfolding `visibleEntries` and rewriting with `projectEntries_split`.
:::
::::

All three T4 theorems take raw `List Json` hypotheses directly (without needing a separate `WellFormed` premise) and are pinned to `[propext, Classical.choice, Quot.sound]`.
Row R5 also pins `#guard (projectEntries branchEntries).any (str · "id" == "b1")` (`SRC/LEAN/CODE/LeanPi/Session.lean:619`), confirming that a bash record placed before the compaction stays in the projected branch subject to later `visibleEntries` context-edit filtering.
The live mutex commit order, final JSON-to-`Message` conversion in `Session.projected`, and disk appends sit outside T4.
