import Specs.SecondarySpecs.Models.Lifecycle

namespace Specs.BoundedPromptRuns

/-- PRIMARY SPEC
In the hand-written RPC model, every acknowledged prompt settles once input stops
with finite work, fairly scheduled steps, and a provider that returns. Veil checked two finite instances.
One allows two prompts, one queued message, aborts, failures, and a retry. The other allows
one prompt, one queued message, one tool-call turn, one shell command, queue clearing, and
manual compaction. These are the two liveness runs in L9.
-/
abbrev boundedPromptSettlement := @Lifecycle.settles.ast

end Specs.BoundedPromptRuns
