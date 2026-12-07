import Specs.SecondarySpecs.Models.ConfigLock
import Specs.SecondarySpecs.Models.ConfigLockTen

namespace Specs.BoundedSettingsLocks

/-- PRIMARY SPEC
In a hand-written finite model of one Pi writer alongside one LeanPi writer (running LeanPi's
production lock client) on an existing `settings.json` file, both disjoint updates to
current-format entries and the initial entry survive. Each writer updates its entry once with
two lock attempts each, and a single process stalls for at most ten whole-second ticks in
total. The model assumes atomic lock-directory creation, atomic file writes, zero-time
retries, and no lock at startup. If `settings.json` starts absent or a process stalls past the
ten-tick limit, the check fails. This covers the passing settings runs in K2 and K7.
-/
abbrev boundedSettingsUpdates := @ConfigLock.data_kept

/-- PRIMARY SPEC
In the same hand-written finite model on `trust.json` (one Pi writer and one LeanPi writer
running LeanPi's production lock client), an unrelated write preserves both the initial
distrust decision (when present) and LeanPi's committed distrust decision. The checked cases
cover `trust.json` present or absent at startup, two lock attempts each, and a single process
stalling for at most ten whole-second ticks in total. The model assumes atomic lock-directory
creation, atomic file writes, zero-time retries, and no lock at startup. Stalls past the
ten-tick limit fail the check. K4, K5, and K7 pin these passing runs.
-/
abbrev boundedTrustUpdates := @ConfigLock.distrust_kept

/-- PRIMARY SPEC
When the existing-file settings model gives ten lock attempts to each of the two writers (one
LeanPi writer using LeanPi's production lock client and one Pi writer), both disjoint updates
to current-format entries and the initial entry survive while one writer stalls for up to ten
whole-second ticks in total. The model assumes atomic lock-directory creation, atomic file
writes, zero-time retries, and no lock at startup. This is the 28,047-state run in D41.
-/
abbrev boundedSettingsWithTenAttempts := @ConfigLockTen.data_kept

end Specs.BoundedSettingsLocks
