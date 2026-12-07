import Specs.SecondarySpecs.Models.Lifecycle

namespace Specs.BoundedPromptRuns

/-- PRIMARY SPEC
Two finite checks use a hand-written model of the tasks that handle prompts sent by another
program. Those tasks call LeanPi’s real run controller. In both setups, once new input
stops, whenever confirmed prompts are still waiting to finish, their count eventually
returns to zero. The checks assume finite work, a provider that finishes each request,
successful output writes, and eventual execution of the specified task steps whenever they
stay ready. The first setup allows up to two prompts, one queued message, prompt failures,
and one retry per started prompt. It also allows one command to abort and one to cancel a
retry. The second allows one prompt, one queued message, one tool-call turn, one shell
command, one queue clear, and one manual summary.
-/
abbrev boundedPromptSettlement := @Lifecycle.settles.ast

end Specs.BoundedPromptRuns
