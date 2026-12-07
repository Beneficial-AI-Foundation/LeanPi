import Specs.SecondarySpecs.Models.Lifecycle

namespace Specs.BoundedPromptRuns

/-- PRIMARY SPEC
This property comes from a hand-written model of RPC mode's threads calling LeanPi's production
run kernel. In the two checked instances, once input stops, the number of acknowledged
prompts awaiting settlement eventually returns to zero whenever it is positive. The model
assumes finite work, a returning provider, and that each specified thread action eventually
runs if it stays enabled. It assumes output writes succeed. The Veil model checker checked two finite instances. These bounded
checks do not prove unbounded workloads. One instance allows two prompts, one queued message,
aborts, prompt failures, and a retry. The other allows one prompt, one queued message, one
tool-call turn, one shell command, queue clearing, and manual compaction. These are the two
eventual-completion (liveness) runs in L9.
-/
abbrev boundedPromptSettlement := @Lifecycle.settles.ast

end Specs.BoundedPromptRuns
