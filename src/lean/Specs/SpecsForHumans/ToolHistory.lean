import Specs.SecondarySpecs.Runtime.Transcript

namespace Specs.ToolHistory

open LeanPi LeanPi.Transcript

/-- PRIMARY SPEC
Suppose every finished assistant message (one that did not end with an error, an abort, or a
deferral) uses distinct tool-call IDs. Then repairing the conversation history produces a
history where every tool result matches an open call of the latest assistant message. In the repaired
history, each retained call has exactly one matching result before the next non-result message
or the end of the history. Repair can supply that result when the original history lacks one.
-/
def pairedToolResults : Prop :=
  ∀ (now : Nat) (messages : Array Message)
    (_h : ∀ m ∈ messages.toList, DistinctCalls m),
    Paired (closePending now messages).toList

/-- PRIMARY SPEC
After repairing the conversation history, the non-result messages equal the original
non-result messages in the same order, with only unfinished assistant messages (those that
ended with an error, an abort, or a deferral) removed. This theorem compares only non-result
messages and makes no claim about which tool results are kept, dropped, or added.
-/
def preservedMessages : Prop :=
  ∀ (now : Nat) (messages : Array Message),
    (closePending now messages).toList.filter (!isResult ·) = messages.toList.filter kept

end Specs.ToolHistory
