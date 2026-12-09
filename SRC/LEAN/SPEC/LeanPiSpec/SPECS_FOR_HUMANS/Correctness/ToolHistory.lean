import SPEC.LeanPiSpec.Definitions.Runtime.Transcript

namespace Specs.ToolHistory

open LeanPi LeanPi.Transcript

/-! Matching tool results to calls in the conversation. -/

/-- PRIMARY SPEC
Suppose each assistant message uses distinct IDs for its tool calls, except for messages
marked as errored, aborted, or deferred. After repair, every tool result answers an open
call from the latest assistant message. Each retained call has exactly one matching result
before the next message of another kind or the end of the history. Repair can supply a
placeholder result for a missing one.
-/
def pairedToolResults : Prop :=
  ∀ (now : Nat) (messages : Array Message)
    (_h : ∀ m ∈ messages.toList, DistinctCalls m),
    Paired (closePending now messages).toList

/-- PRIMARY SPEC
Set tool results aside in both histories. The repaired history contains the same remaining
messages in the same order, except that repair removes assistant messages marked as errored,
aborted, or deferred. It keeps assistant messages marked as having stopped normally.
-/
def preservedMessages : Prop :=
  ∀ (now : Nat) (messages : Array Message),
    (closePending now messages).toList.filter (!isResult ·) = messages.toList.filter kept

end Specs.ToolHistory
