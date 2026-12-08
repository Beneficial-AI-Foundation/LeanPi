import SPEC.LeanPiSpec.Definitions.Models.Lifecycle

namespace Specs.BoundedPromptRuns

/-- FINITE MODEL CHECK
Two finite checks use a hand-written model of the tasks that handle prompts sent by another
program. Those tasks call LeanPi’s real run controller. In both setups, once new input
stops, any positive count of prompts acknowledged as started and still awaiting an end
notice eventually returns to zero. A started prompt still counts if it fails or is stopped.
The checks assume finite work, a provider that finishes each request, and eventual execution
of the specified task steps whenever they stay ready. Both setups keep one session and take
waiting messages from the queues one at a time. Writes to the output channel and session
file succeed in the model, which tests prompt-task failure separately. The first setup
allows up to two prompts, one queued message, prompt failures, and one retry per started
prompt. It also allows one command to abort and one to cancel a retry. The second allows one
prompt, one queued message, one tool-call turn, one shell command, one queue clear, and one
manual summary.
-/
abbrev boundedPromptSettlement := @Lifecycle.settles.ast

end Specs.BoundedPromptRuns
