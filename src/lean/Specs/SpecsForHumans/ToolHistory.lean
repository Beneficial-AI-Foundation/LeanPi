import Specs.SecondarySpecs.Runtime.Transcript

namespace Specs.ToolHistory

open LeanPi LeanPi.Transcript

/-- PRIMARY SPEC
If each finished assistant message uses distinct tool call identifiers, repairing the conversation
history produces a history in which each tool result matches an open call and each finished
call receives a result.
-/
def pairedToolResults : Prop :=
  ∀ (now : Nat) (messages : Array Message)
    (_h : ∀ m ∈ messages.toList, DistinctCalls m),
    Paired (closePending now messages).toList

/-- PRIMARY SPEC
After repairing the history, the non-result messages are the original messages with
unfinished assistant messages removed.
-/
def preservedMessages : Prop :=
  ∀ (now : Nat) (messages : Array Message),
    (closePending now messages).toList.filter (!isResult ·) = messages.toList.filter kept

end Specs.ToolHistory
