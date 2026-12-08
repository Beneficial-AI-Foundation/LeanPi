import CODE.LeanPi.Types

/-!
# Tool-call guards

A model-issued tool call runs only with a `Permit` for it, and `authorizeCall` is the only
function that makes one. It gives a permit only if the call was not truncated, the run was not
aborted, the tool is known, every guard returned `none` without throwing, and the run was still
not aborted after the guards. The decision itself is the pure `checkGate`, and the guards are
combined by `firstDenial`; the theorems below are about those two. That `authorizeCall` feeds
them the real guard results and abort reads is checked by review and by the agent tests, not by
a proof.
-/

namespace LeanPi.Guard

/-- Evidence that `authorizeCall` allowed `call` to run. The constructor is private, and the
constructor audit in the root module checks that `authorizeCall` is the only code that uses it. -/
structure Permit (call : ToolCall) where private mk ::

/-- Why a tool call was not allowed to run. -/
inductive Rejection where
  /-- The response hit the output token limit, so the arguments may be cut off. -/
  | truncated
  /-- The run was aborted, before or during the guards. -/
  | aborted
  /-- No active tool has the call's name. -/
  | unknownTool
  /-- A guard returned this reason, or threw. -/
  | blocked (reason : String)

/-- Run `guards` in order and return the first reason one of them gives. The guards after it
do not run. -/
def firstDenial [Monad m] : List (m (Option String)) → m (Option String)
  | [] => pure none
  | guard :: rest => do
    match ← guard with
    | some reason => pure (some reason)
    | none => firstDenial rest

theorem firstDenial_none (os : List (Option String)) :
    firstDenial (m := Id) (os.map pure) = none ↔ ∀ o ∈ os, o = none := by
  induction os with
  | nil => simp [firstDenial]; rfl
  | cons o os ih => cases o <;> simp [firstDenial, ih]

/-- The decision for one call, in the order the checks run. `abortedAfter` is read after the
guards. -/
def checkGate (truncated abortedBefore known : Bool) (denial : Option String)
    (abortedAfter : Bool) : Except Rejection Unit :=
  if truncated then .error .truncated
  else if abortedBefore then .error .aborted
  else if !known then .error .unknownTool
  else match denial with
    | some reason => .error (.blocked reason)
    | none => if abortedAfter then .error .aborted else .ok ()

theorem checkGate_ok (t a k : Bool) (d : Option String) (a' : Bool) :
    checkGate t a k d a' = .ok () ↔ t = false ∧ a = false ∧ k = true ∧ d = none ∧ a' = false := by
  cases t <;> cases a <;> cases k <;> cases d <;> cases a' <;> simp [checkGate]

/--
Check a tool call and return a `Permit` for it if every check passes (see `checkGate`). No guard
runs for a truncated, aborted or unknown call. A guard that throws blocks the call, with the
reason `Extension {name} tool_call failed: {error}`. The abort flag is read again after the
guards, unless one of them blocked the call.
-/
def authorizeCall (call : ToolCall) (truncated known : Bool) (aborted : BaseIO Bool)
    (guards : List (String × (ToolCall → IO (Option String)))) :
    IO (Except Rejection (Permit call)) := do
  let abortedBefore ← if truncated then pure false else aborted
  let denial ← if truncated || abortedBefore || !known then pure none else
    firstDenial <| guards.map fun (name, guard) =>
      try guard call catch error => pure (some s!"Extension {name} tool_call failed: {error}")
  let abortedAfter ← if truncated || abortedBefore || !known || denial.isSome then pure false
    else aborted
  return (checkGate truncated abortedBefore known denial abortedAfter).map fun _ => Permit.mk

end LeanPi.Guard
