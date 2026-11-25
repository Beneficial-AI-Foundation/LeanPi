module

public import Veil

/-!
# Smoke test for the Veil setup

A lock-based mutex: a process may enter the critical section only while the lock is free, and
it frees the lock when it leaves. The file checks the `mutex` safety property twice:

* `#model_check` explores every reachable state of a two-process instance;
* `#check_invariants` checks with the SMT solver cvc5 that `mutex` and `locked_if_critical`
  together are an inductive invariant, for any number of processes. Veil trusts cvc5's answer:
  it does not rebuild it as a Lean proof.

Building this file runs both checks; `lake build LeanPiSpec` fails if either fails.
-/

veil module Smoke

type process

individual locked : Bool
relation critical : process → Bool

#gen_state

after_init {
  locked := false
  critical P := false
}

action enter (p : process) {
  require ¬ locked
  locked := true
  critical p := true
}

action leave (p : process) {
  require critical p
  critical p := false
  locked := false
}

safety [mutex] critical P ∧ critical Q → P = Q
invariant [locked_if_critical] critical P → locked

#gen_spec

-- `interpreted`: a compiled checker would link this package's C shim (curl, libyaml) too.
#model_check interpreted { process := Fin 2 } { }

#check_invariants

end Smoke
