import Specs.SecondarySpecs.Models.Lifecycle

namespace Specs.BoundedPromptRuns

/-- PRIMARY SPEC
This property comes from a hand-written model of RPC mode's threads calling LeanPi's production
run kernel. Once input stops, every acknowledged prompt finishes and emits its settlement
notification, assuming finite work, fair scheduling (every enabled step eventually runs), and a
provider that returns. The Veil model checker checked two finite instances. These bounded
checks do not prove unbounded workloads. One instance allows two prompts, one queued message,
aborts, prompt failures, and a retry. The other allows one prompt, one queued message, one
tool-call turn, one shell command, queue clearing, and manual compaction. These are the two
eventual-completion (liveness) runs in L9.
-/
abbrev boundedPromptSettlement := @Lifecycle.settles.ast

end Specs.BoundedPromptRuns
