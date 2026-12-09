# Stability

The production run controller has proofs for prompt and worker admission, stopping,
queue accounting, notice order, shell records, and manual summaries. These proofs
describe the controller's steps under their stated conditions.

The RPC summary task releases the slot before it sends its end notice. The controller
can admit a new prompt after release when no prompt is active.
[RPC summary implementation](../../../../CODE/LeanPi/RpcSession.lean#L245-L254),
[prompt admission step](../../../../CODE/LeanPi/Lifecycle.lean#L220-L223).

## Open obligations

Eventual settlement for arbitrary workloads remains open. The hand-written RPC model
calls the production controller and checks the `settles` property in two finite runs.
When commands stop arriving and internal steps that remain ready eventually run, the
number of started prompts awaiting an end notice eventually reaches zero. The model
assumes finite work and provider calls that return. It uses one session, reads queue
items one at a time, and assumes that output and session writes succeed. It models
prompt-task failure separately.

| Checked workload | Bound | Result |
| --- | --- | --- |
| [Aborts and retries](../../Definitions/Models/Lifecycle.lean#L1087-L1095) | At most two prompts, one queued message, one abort command and one retry cancellation. Prompt tasks can fail. Each started prompt gets at most one retry. | No violation over 60,318 product states. |
| [Tools and manual summary](../../Definitions/Models/Lifecycle.lean#L1099-L1107) | One prompt, one queued message, one tool-call turn, one shell command, one queue clear, and one manual summary. | No violation over 87,993 product states. |

The [empty-continuation mutation](../../Definitions/Models/Lifecycle.lean#L1109-L1120)
violates settlement. In that run the controller can continue with an empty queue. The
model also records the separate [production queue counterexample](../../../../../../FV-LEDGER.md)
in rows L6 and R3. `tests/rpc.py` exercises settling, cancellation, and shutdown on local
fixtures.

## Trust

The proofs use Lean's kernel and its standard axioms. The constructor audit and source
checks tie the controller to its code callers. The notice-order proof describes a
sequence of controller events. Applying that result to RPC assumes mutex exclusion,
ordered writes while holding the mutex, and the absence of the abandoned start event.
The temporal verdicts depend on the hand-written thread model, Veil's temporal checker,
and the two workload bounds above.
