import Specs.SecondarySpecs.Models.ConfigLock
import Specs.SecondarySpecs.Models.ConfigLockTen

namespace Specs.BoundedSettingsLocks

/-- PRIMARY SPEC
In a hand-written finite model of one Pi writer alongside one LeanPi writer (running LeanPi's
production lock client) on an existing `settings.json` file, each writer attempts one update to its own
current-format entry, with up to two lock attempts each. Every commit preserves the initial
entry and any entry the other writer has already committed. One process may stall for at most
ten whole-second ticks in total. The model assumes atomic lock-directory creation, atomic file writes, zero-time
retries, and no lock at startup. The checker finds a lost update when Pi computes from an
absent file before locking, even with no stall. With an existing file, allowing eleven ticks
also admits a lost update. This covers the passing settings runs in K2 and K7.
-/
abbrev boundedSettingsUpdates := @ConfigLock.data_kept

/-- PRIMARY SPEC
In the same hand-written finite model on `trust.json` (one Pi writer and one LeanPi writer
running LeanPi's production lock client), an unrelated write preserves both the initial
distrust decision (when present) and LeanPi's committed distrust decision. The checked cases
cover `trust.json` present or absent at startup, two lock attempts each, and a single process
stalling for at most ten whole-second ticks in total. The model assumes atomic lock-directory
creation, atomic file writes, zero-time retries, and no lock at startup. Allowing eleven ticks
admits a schedule that loses a distrust decision, whether the trust file starts present or
absent. K4, K5, and K7 pin these passing runs.
-/
abbrev boundedTrustUpdates := @ConfigLock.distrust_kept

/-- PRIMARY SPEC
In the existing-file settings model with one LeanPi writer (using LeanPi's production lock
client) and one Pi writer, ten lock attempts per writer, and one writer stalling for up to ten
whole-second ticks in total, every commit preserves the initial entry and any entry the other
writer has already committed. The model assumes atomic lock-directory creation, atomic file
writes, zero-time retries, and no lock at startup. This is the 28,047-state run in D41.
-/
abbrev boundedSettingsWithTenAttempts := @ConfigLockTen.data_kept

end Specs.BoundedSettingsLocks
