import CODE.LeanPi.Lock

namespace LeanPi.Lock

/-- `Run v cfg s h`: some events lead from `LockClient.init` to `s`, and `h` lists each of them
with the effect it returned, in order. -/
inductive Run (v : LockVariant) (cfg : LockConfig) : LockClient → List (LockEvent × LockEffect) → Prop
  | init : Run v cfg LockClient.init []
  | step {s : LockClient} {h : List (LockEvent × LockEffect)} (e : LockEvent) :
      Run v cfg s h → Run v cfg (lockStep v cfg s e).1 (h ++ [(e, (lockStep v cfg s e).2)])

/-- The `mkdir` calls in a history. -/
def mkdirs (h : List (LockEvent × LockEffect)) : Nat :=
  (h.filter fun x => x.2 == .mkdir).length

/-- The history since a verify that found the lock still the client's, in which the client only
touched the lock, recorded the touch, or ignored events. -/
def VerifiedSince (h : List (LockEvent × LockEffect)) : Prop :=
  ∃ h₁ h₂, h = h₁ ++ (.verifyResult true, .sample) :: h₂ ∧
    ∀ x ∈ h₂, x.2 = .touch ∨ x.2 = .recordTouch ∨ x.2 = .none

/-- The history since a stat that found a lock older than `staleMs`, in which every event was
ignored. -/
def StaleSince (staleMs : Nat) (h : List (LockEvent × LockEffect)) : Prop :=
  ∃ h₁ h₂ age, h = h₁ ++ (.statResult true age, .stat2) :: h₂ ∧ staleMs < age ∧
    ∀ x ∈ h₂, x.2 = .none

end LeanPi.Lock
