import Specs.SecondarySpecs.Models.ConfigLock
import Specs.SecondarySpecs.Models.ConfigLockTen

namespace Specs.BoundedSettingsLocks

/-- PRIMARY SPEC
In the hand-written model of one LeanPi writer and one Pi writer using an existing
settings file, disjoint updates to current-format entries survive with two lock attempts each
and a single process stalling for at most ten whole ticks. Lock-directory creation and
publication of writes are atomic in the model. This covers the passing settings runs in K2
and K7.
-/
abbrev boundedSettingsUpdates := @ConfigLock.data_kept

/-- PRIMARY SPEC
In the hand-written trust-file model, an unrelated write preserves a stored distrust
decision. This holds in the checked cases with the file present or absent initially, a Pi and
a LeanPi writer, two lock attempts each, and a single process late by at most ten whole ticks.
The model assumes atomic lock-directory creation and publication of writes. K4, K5, and K7
pin these runs.
-/
abbrev boundedTrustUpdates := @ConfigLock.distrust_kept

/-- PRIMARY SPEC
In the checked settings model with an existing file, disjoint updates by the two
writers survive when both get ten lock attempts and one writer stalls for up to ten whole
ticks. The model assumes atomic lock-directory creation and publication of writes.
This is the 28,047-state run in D41.
-/
abbrev boundedSettingsWithTenAttempts := @ConfigLockTen.data_kept

end Specs.BoundedSettingsLocks
