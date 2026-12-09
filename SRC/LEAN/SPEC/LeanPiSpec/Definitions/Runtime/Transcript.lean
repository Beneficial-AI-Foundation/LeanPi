import CODE.LeanPi.Transcript

namespace LeanPi.Transcript

/-- The ids of the calls still open after `messages`, starting from `o`, or `none` if a
result answers no open call or a message other than a result arrives while a call is open. -/
def openAfter : List String → List Message → Option (List String)
  | o, [] => some o
  | o, .toolResult r :: rest =>
    if o.contains r.toolCallId then openAfter (o.erase r.toolCallId) rest else none
  | o, .assistant a :: rest =>
    if o.isEmpty then openAfter ((toolCalls a).map (·.id)) rest else none
  | o, _ :: rest => if o.isEmpty then openAfter [] rest else none

/-- Every result answers an open call, and every call is answered in time. -/
def Paired (messages : List Message) : Prop := openAfter [] messages = some []

/-- The precondition: the call ids of a finished assistant message are distinct. -/
def DistinctCalls (message : Message) : Prop :=
  ∀ a, message = .assistant a → unfinished a = false → ((toolCalls a).map (·.id)).Nodup

/-- Whether a message is a tool result. -/
def isResult : Message → Bool
  | .toolResult _ => true
  | _ => false

/-- Whether a message is kept: everything but results and unfinished assistant messages. -/
def kept : Message → Bool
  | .toolResult _ => false
  | .assistant a => !unfinished a
  | _ => true

end LeanPi.Transcript
