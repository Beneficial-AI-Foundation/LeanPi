import CODE.LeanPi.Types

/-!
# Tool-call pairing in provider-visible history

Before every provider call, `Agent.runMessages` passes the history through `closePending`, which
pairs each tool call with exactly one result:

- a result for a call of the latest assistant message is kept, and closes that call;
- a result that answers no open call is dropped;
- a system message that arrives while calls are open is held, and follows their results;
- before any other message, and at the end, each call still open gets a synthetic error result;
- an assistant message that stopped with an error, an abort or a deferral is dropped, with its
  calls, since its turn did not finish.

`closePending` is pure: the caller passes the time stamp of the synthetic results. The switches
`closeTrailing` and `keepUnmatched` select earlier or mutant behaviour for the ledger's traces;
production passes neither. The theorems are in `PROOF.LeanPiProofs.Code.TranscriptTheorems`.
-/

namespace LeanPi.Transcript

/-- The tool calls of an assistant message, in order. -/
def toolCalls (message : AssistantMessage) : List ToolCall :=
  message.content.toList.filterMap fun
    | .toolCall call => some call
    | _ => none

/-- Whether an assistant message ended its turn without finishing it. -/
def unfinished (message : AssistantMessage) : Bool :=
  [StopReason.error, .aborted, .deferred].contains message.stopReason

/-- The result that stands in for a call that has none. -/
def missingResult (now : Nat) (call : ToolCall) : Message :=
  .toolResult {
    toolCallId := call.id
    toolName := call.name
    content := #[.text { text := "No result provided" }]
    timestamp := now
    isError := true }

/-- `closePending`'s state: the output so far, the calls still open and the held system
messages. -/
structure Pairing where
  history : Array Message := #[]
  pending : List ToolCall := []
  held : Array Message := #[]

/-- Close the open calls: their synthetic results, then the held system messages. -/
def Pairing.close (now : Nat) (st : Pairing) : Array Message :=
  st.history ++ (st.pending.map (missingResult now)).toArray ++ st.held

/-- Take the next message of the history. -/
def Pairing.next (now : Nat) (keepUnmatched : Bool) (st : Pairing) (message : Message) : Pairing :=
  match message with
  | .toolResult result =>
    if st.pending.any (·.id == result.toolCallId) then
      { st with pending := st.pending.filter (·.id != result.toolCallId),
                history := st.history.push message }
    else if keepUnmatched then { st with history := st.history.push message }
    else st
  | .system _ =>
    if !st.pending.isEmpty then { st with held := st.held.push message }
    else { history := (st.close now).push message }
  | .assistant reply =>
    if unfinished reply then { history := st.close now }
    else { history := (st.close now).push message, pending := toolCalls reply }
  | _ => { history := (st.close now).push message }

/-- Pair every tool call of `messages` with exactly one result. `now` stamps the synthetic
results. With `closeTrailing := false` (the behaviour before Pi parity), calls still open at the
end stay open; with `keepUnmatched := true` (a mutant), results that answer no open call are
kept. -/
def closePending (now : Nat) (messages : Array Message) (closeTrailing : Bool := true)
    (keepUnmatched : Bool := false) : Array Message :=
  let st := messages.foldl (Pairing.next now keepUnmatched) {}
  if closeTrailing then st.close now else st.history ++ st.held

end LeanPi.Transcript
