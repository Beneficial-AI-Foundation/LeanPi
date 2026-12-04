import LeanPi.Transcript

/-!
# Theorems about tool-call pairing

`openAfter` reads a history and tracks the calls that still need a result. A history is
*paired* when every result answers a call of the latest assistant message that is still open,
every call is answered before the next message that is not a result, and no call is open at the
end. `closePending_paired` proves that `closePending`'s output is paired whenever the call ids of
each finished assistant message are distinct, and `closePending_kept` that it keeps every message
except results, in order, dropping only unfinished assistant messages.
-/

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

theorem openAfter_append (o : List String) (xs ys : List Message) :
    openAfter o (xs ++ ys) = (openAfter o xs).bind (openAfter · ys) := by
  induction xs generalizing o with
  | nil => simp [openAfter]
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append, openAfter] <;> (try split) <;> simp_all

/-- Synthetic results close exactly the open calls, in order. -/
theorem openAfter_missing (now : Nat) (calls : List ToolCall) (h : (calls.map (·.id)).Nodup) :
    openAfter (calls.map (·.id)) (calls.map (missingResult now)) = some [] := by
  induction calls with
  | nil => simp [openAfter]
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp [openAfter, missingResult, ih h.2]

/-- System messages pass when no call is open. -/
theorem openAfter_system (held : List Message) (h : ∀ m ∈ held, ∃ s, m = .system s) :
    openAfter [] held = some [] := by
  induction held with
  | nil => simp [openAfter]
  | cons m ms ih =>
    obtain ⟨s, rfl⟩ := h m List.mem_cons_self
    simp [openAfter, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem erase_map_nodup (calls : List ToolCall) (id : String) (h : (calls.map (·.id)).Nodup) :
    (calls.map (·.id)).erase id = (calls.filter (·.id != id)).map (·.id) := by
  induction calls with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hc : c.id = id
    · subst hc
      have : cs.filter (·.id != c.id) = cs := by
        rw [List.filter_eq_self]
        intro x hx
        have : x.id ∈ cs.map (·.id) := List.mem_map_of_mem hx
        simp only [bne_iff_ne, ne_eq]
        intro he; exact h.1 (he ▸ this)
      simp [this]
    · simp [hc, ih h.2]

/-- What stays true while `closePending` walks the history. -/
structure Pairing.Ok (st : Pairing) : Prop where
  paired : openAfter [] st.history.toList = some (st.pending.map (·.id))
  nodup : (st.pending.map (·.id)).Nodup
  held : ∀ m ∈ st.held.toList, ∃ s, m = .system s

theorem Pairing.close_paired (now : Nat) (st : Pairing) (h : st.Ok) :
    openAfter [] (st.close now).toList = some [] := by
  simp only [Pairing.close, Array.toList_append, openAfter_append, h.paired,
    Option.bind_some, openAfter_missing now _ h.nodup]
  exact openAfter_system _ h.held

/-- The precondition: the call ids of a finished assistant message are distinct. -/
def DistinctCalls (message : Message) : Prop :=
  ∀ a, message = .assistant a → unfinished a = false → ((toolCalls a).map (·.id)).Nodup

theorem Pairing.next_ok (now : Nat) (st : Pairing) (h : st.Ok) (m : Message)
    (hm : DistinctCalls m) : (st.next now false m).Ok := by
  have hc := st.close_paired now h
  cases m with
  | toolResult r =>
    simp only [Pairing.next]
    split
    · rename_i hany
      refine ⟨?_, ?_, h.held⟩
      · have hmem : r.toolCallId ∈ st.pending.map (·.id) := by
          simp only [List.any_eq_true, beq_iff_eq] at hany
          obtain ⟨c, hc, he⟩ := hany
          exact List.mem_map.mpr ⟨c, hc, he⟩
        simp [Array.toList_push, openAfter_append, h.paired, openAfter, hmem,
          erase_map_nodup _ _ h.nodup]
      · exact h.nodup.sublist (List.Sublist.map _ List.filter_sublist)
    · split
      · simp at *
      · exact h
  | system s =>
    simp only [Pairing.next]
    split
    · exact ⟨h.paired, h.nodup, by
        intro x hx
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h.held x hx
        · exact ⟨s, rfl⟩⟩
    · refine ⟨?_, by simp, by simp⟩
      simp [Array.toList_push, openAfter_append, hc, openAfter]
  | assistant a =>
    simp only [Pairing.next]
    split
    · exact ⟨by simpa using hc, by simp, by simp⟩
    · rename_i hu
      refine ⟨?_, hm a rfl (by simpa using hu), by simp⟩
      simp [Array.toList_push, openAfter_append, hc, openAfter]
  | _ =>
    simp only [Pairing.next]
    refine ⟨?_, by simp, by simp⟩
    simp [Array.toList_push, openAfter_append, hc, openAfter]

/-- `closePending`'s output is paired, if every finished assistant message has distinct call ids. -/
theorem closePending_paired (now : Nat) (messages : Array Message)
    (h : ∀ m ∈ messages.toList, DistinctCalls m) :
    Paired (closePending now messages).toList := by
  unfold closePending Paired
  simp only [ite_true]
  suffices ∀ (ms : List Message) (st : Pairing), st.Ok → (∀ m ∈ ms, DistinctCalls m) →
      (ms.foldl (Pairing.next now false) st).Ok by
    rw [← Array.foldl_toList]
    exact Pairing.close_paired now _ (this _ {} ⟨by simp [openAfter], by simp, by simp⟩ h)
  intro ms
  induction ms with
  | nil => intro st hs _; exact hs
  | cons m ms ih =>
    intro st hs hms
    exact ih _ (st.next_ok now hs m (hms m List.mem_cons_self))
      (fun x hx => hms x (List.mem_cons_of_mem _ hx))

/-! ## Nothing else is lost -/

/-- Whether a message is a tool result. -/
def isResult : Message → Bool
  | .toolResult _ => true
  | _ => false

/-- Whether a message is kept: everything but results and unfinished assistant messages. -/
def kept : Message → Bool
  | .toolResult _ => false
  | .assistant a => !unfinished a
  | _ => true

@[simp] theorem isResult_system (m) : isResult (.system m) = false := rfl
@[simp] theorem isResult_user (m) : isResult (.user m) = false := rfl
@[simp] theorem isResult_assistant (m) : isResult (.assistant m) = false := rfl
@[simp] theorem isResult_toolResult (m) : isResult (.toolResult m) = true := rfl
@[simp] theorem isResult_bashExecution (m) : isResult (.bashExecution m) = false := rfl
@[simp] theorem isResult_custom (m) : isResult (.custom m) = false := rfl
@[simp] theorem isResult_branchSummary (m) : isResult (.branchSummary m) = false := rfl
@[simp] theorem isResult_compactionSummary (m) : isResult (.compactionSummary m) = false := rfl
@[simp] theorem isResult_other (m) : isResult (.other m) = false := rfl
@[simp] theorem kept_system (m) : kept (.system m) = true := rfl
@[simp] theorem kept_user (m) : kept (.user m) = true := rfl
@[simp] theorem kept_bashExecution (m) : kept (.bashExecution m) = true := rfl
@[simp] theorem kept_custom (m) : kept (.custom m) = true := rfl
@[simp] theorem kept_branchSummary (m) : kept (.branchSummary m) = true := rfl
@[simp] theorem kept_compactionSummary (m) : kept (.compactionSummary m) = true := rfl
@[simp] theorem kept_other (m) : kept (.other m) = true := rfl
@[simp] theorem kept_toolResult (m) : kept (.toolResult m) = false := rfl
@[simp] theorem kept_assistant (a) : kept (.assistant a) = !unfinished a := rfl

theorem missing_results (now : Nat) (calls : List ToolCall) :
    (calls.map (missingResult now)).filter (!isResult ·) = [] := by
  induction calls <;> simp_all [missingResult]

/-- `closePending` keeps every message but results, in order, and drops only unfinished assistant
messages: a held system message is moved after the results, never lost. -/
theorem closePending_kept (now : Nat) (messages : Array Message) :
    (closePending now messages).toList.filter (!isResult ·) = messages.toList.filter kept := by
  unfold closePending
  simp only [ite_true]
  suffices ∀ (ms : List Message) (st : Pairing) (done : List Message),
      st.history.toList.filter (!isResult ·) ++ st.held.toList = done.filter kept →
      (∀ m ∈ st.held.toList, ∃ s, m = .system s) →
      ((ms.foldl (Pairing.next now false) st).close now).toList.filter (!isResult ·) =
        (done ++ ms).filter kept by
    rw [← Array.foldl_toList]
    simpa using this messages.toList {} [] (by simp) (by simp)
  intro ms
  induction ms with
  | nil =>
    intro st done h _
    have hs : st.held.toList.filter (!isResult ·) = st.held.toList := by
      rw [List.filter_eq_self]; intro m hm; obtain ⟨s, rfl⟩ := ‹∀ m ∈ st.held.toList, _› m hm; rfl
    simp [Pairing.close, List.filter_append, missing_results, hs, ← h]
  | cons m ms ih =>
    intro st done h hh
    have hs : st.held.toList.filter (!isResult ·) = st.held.toList := by
      rw [List.filter_eq_self]; intro x hx; obtain ⟨s, rfl⟩ := hh x hx; rfl
    rw [List.foldl_cons, show done ++ m :: ms = (done ++ [m]) ++ ms by simp]
    apply ih
    · cases m with
      | toolResult r =>
        simp only [Pairing.next]
        split
        · simp [Array.toList_push, List.filter_append, h]
        · split
          · simp at *
          · simp [List.filter_append, h]
      | system s =>
        simp only [Pairing.next]
        split
        · simp [Array.toList_push, List.filter_append, List.filter_cons, ← h]
        · simp [Pairing.close, Array.toList_push, List.filter_append, List.filter_cons, missing_results, hs, ← h]
      | assistant a =>
        simp only [Pairing.next]
        split
        · rename_i hu
          simp [Pairing.close, List.filter_append, missing_results, hs, hu, ← h]
        · rename_i hu
          simp [Pairing.close, Array.toList_push, List.filter_append, missing_results, hs, hu, ← h]
      | _ =>
        simp [Pairing.next, Pairing.close, Array.toList_push, List.filter_append, List.filter_cons,
          missing_results, hs, ← h]
    · cases m with
      | toolResult r =>
        simp only [Pairing.next]; split
        · exact hh
        · split <;> exact hh
      | system s =>
        simp only [Pairing.next]; split
        · intro x hx
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hh x hx
          · exact ⟨s, rfl⟩
        · simp
      | assistant a => simp only [Pairing.next]; split <;> simp
      | _ => simp [Pairing.next]

/-! ## Build-time checks

Each `ledger:` comment names a part of a row of `FV-LEDGER.md`.
-/

private def call (id : String) : ContentBlock := .toolCall { id, name := "read", arguments := Lean.Json.null }

private def asks (ids : List String) (reason : StopReason := .toolUse) : Message :=
  let reply : AssistantMessage := {
    content := (ids.map call).toArray, api := "", provider := "", model := ""
    stopReason := reason, timestamp := 0 }
  .assistant reply

private def answer (id : String) : Message :=
  .toolResult { toolCallId := id, toolName := "read", content := #[], isError := false, timestamp := 0 }

private def say (text : String) : Message := .user { content := .text text, timestamp := 0 }

private def note : Message := .system { content := .text "note", timestamp := 0 }

private def paired (messages : Array Message) : Bool := openAfter [] messages.toList == some []

private def resultIds (messages : Array Message) : List String :=
  messages.toList.filterMap fun | .toolResult r => some r.toolCallId | _ => none

/-- A history that ends with a batch of calls that has no results. -/
private def trailing : Array Message := #[say "go", asks ["x", "y"], answer "x"]

-- ledger: T1 canary
#guard openAfter [] trailing.toList == some ["y"]

-- ledger: T1 failing
#guard !paired (closePending 0 trailing (closeTrailing := false))

-- ledger: T1 verdict
#guard paired (closePending 0 trailing) && resultIds (closePending 0 trailing) == ["x", "y"]

-- ledger: T1 mutant
#guard !paired (closePending 0 trailing (closeTrailing := false))

/-- A system message arrives between a call and its result; one call has no result; a result
answers no call; an aborted reply is dropped with its call. -/
private def mixed : Array Message :=
  #[say "go", asks ["x", "y"], note, answer "x", answer "z", say "more", asks ["w"] .aborted,
    answer "w", say "end"]

-- ledger: T2 canary
#guard paired (closePending 0 mixed) && resultIds (closePending 0 mixed) == ["x", "y"] &&
  (closePending 0 mixed).toList.filter (!isResult ·) == mixed.toList.filter kept &&
  ((closePending 0 mixed).toList.drop 4).head? == some note

-- ledger: T2 mutant
#guard !paired (closePending 0 mixed (keepUnmatched := true))

end LeanPi.Transcript
