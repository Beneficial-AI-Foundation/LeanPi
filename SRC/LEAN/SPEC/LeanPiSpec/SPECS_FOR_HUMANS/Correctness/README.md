# Correctness

The Lean proofs cover conversation history, tool results, credential entry updates,
and what the lock client checks before acting. The file-lock refinements prove
properties for reachable states of hand-written models coupled to the production lock
controller. Each spec states its initial state, participating processes, and timing or
ownership conditions.

## Open obligations

Concurrent updates outside the model conditions remain open. The proofs do not cover
partial writes or wall-clock scheduling outside their hypotheses. The bounded runs
below have fixed process counts. `tests/datasafety.py` checks session writes and recovery
with local files. `tests/oauth.py` exercises login and refresh write-back against a
local fixture.

### Settings and trust

The two writers perform one operation each on disjoint current-format entries. LeanPi
uses its real lock controller. The model starts with no lock, treats directory creation
and file publication as separate indivisible steps, and counts retries as taking zero
ticks. Each tick is one second. At most one writer can stall in a run. A stall tick
can advance the clock only while that writer is the sole process mid-operation.
The stall budget counts all such ticks over the run. A writer can give up when its
attempts run out.

| Check | Passing runs | Failing runs |
| --- | --- | --- |
| Settings updates, two attempts | [Existing settings](../../Definitions/Models/ConfigLock.lean#L461-L466) preserve both writers' entries at zero stall and [at ten ticks](../../Definitions/Models/ConfigLock.lean#L611-L616). | Starting [without a settings file](../../Definitions/Models/ConfigLock.lean#L487-L493) can lose an update even at zero stall, because Pi prepares its new file before locking. An existing file can lose an update [at eleven ticks](../../Definitions/Models/ConfigLock.lean#L627-L634). |
| Trust updates, two attempts | The [present](../../Definitions/Models/ConfigLock.lean#L557-L562) and [absent](../../Definitions/Models/ConfigLock.lean#L584-L589) file cases preserve distrust at zero stall. They also pass at ten ticks with the file [present](../../Definitions/Models/ConfigLock.lean#L638-L643) or [absent](../../Definitions/Models/ConfigLock.lean#L665-L670). | An unrelated write can lose a distrust decision at eleven ticks with the file [present](../../Definitions/Models/ConfigLock.lean#L654-L661) or [absent](../../Definitions/Models/ConfigLock.lean#L681-L688). |
| Settings updates, ten attempts | The [ten-attempt run](../../Definitions/Models/ConfigLockTen.lean#L416-L421) starts with existing settings and allows up to ten ticks of stall. Every save preserves the starting and other writer's saved entries over 28,047 checked states. | The pinned ten-attempt run covers this one setup. |

### Credentials

The file starts with both providers' entries and no lock. Each process can attempt
one operation. Creating the lock directory and publishing the file are distinct,
indivisible steps. While awaiting a response, LeanPi checks the lock before the
clock advances unless it uses its stall allowance. A response can arrive before
the check in that tick. A response counts as successful only before 15 ticks of
waiting. The model uses millisecond timestamp precision. Pi's precision probe can
repeat a timestamp within one second. Other updates get distinct timestamps.

A stall tick advances the clock only while the designated staller is the sole
overdue process. The stall budget counts all such ticks over the run.

- **Freshness.** With one LeanPi refresher, one Pi startup reader and one Pi writer,
  no LeanPi save follows an earlier-tick loss of its lock at
  [zero stall](../../Definitions/Models/AuthLock.lean#L790-L795) or
  [nine ticks of stall by one process](../../SECONDARY_SPECS/Slow/AuthLockThreshold.lean#L689-L695).
  At nine ticks a save can follow lock loss in the same tick.
  [At ten ticks](../../SECONDARY_SPECS/Slow/AuthLockThreshold.lean#L697-L703),
  a save can follow an earlier-tick loss. Replacing the Pi writer with a Pi refresher
  [at zero stall](../../Definitions/Models/AuthLock.lean#L816-L844) preserves the
  earlier-tick property in the finite check but allows lock loss and token reuse.
- **Other provider's entry.** With one LeanPi refresher, one Pi startup reader
  and one Pi writer, a LeanPi save keeps the other provider's current entry in the
  [zero-stall run](../../Definitions/Models/AuthLock.lean#L790-L795) and
  [eight-tick run](../../SECONDARY_SPECS/Slow/AuthLockThreshold.lean#L664-L671).
  At [nine ticks](../../SECONDARY_SPECS/Slow/AuthLockThreshold.lean#L681-L687),
  a LeanPi save can overwrite the Pi writer's entry.

## Trust

Lean's kernel checks the theorems with its standard axioms. For the settings and
credential safety refinements, Veil reconstructs cvc5's answers as Lean proofs.
The model of Pi 1.5.2, its lock library and the I/O around each kernel call was
written by hand. The source audit pins the reviewed call sites. Applying the results
to real files assumes that the C file shims, filesystem calls and Pi's implementation
match the cited model steps. The finite Veil runs use 63-bit state fingerprints.
