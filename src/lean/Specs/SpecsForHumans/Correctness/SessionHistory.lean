import LeanPi.Session

namespace Specs.SessionHistory

/-- PRIMARY SPEC
Starting with a well-formed session, a successful insertion preserves nonempty unique entry
identifiers, earlier parents, and the index from identifiers to entries.
-/
def sessionTreeAfterInsert : Prop :=
  type_of% (@LeanPi.Session.insert_wellFormed)

/-- PRIMARY SPEC
In a well-formed session, giving the active-branch walk more steps than its existing limit
does not add any entries to the result.
-/
def sessionBranchBound : Prop :=
  type_of% (@LeanPi.Session.activeEntries_fuel)

/-- PRIMARY SPEC
When the last compaction has a distinct identifier and no earlier active-branch entry has
its anchor identifier, projection returns the compaction and the entries after it.
-/
def sessionCompactionWithoutAnchor : Prop :=
  type_of% (@LeanPi.Session.projectEntries_noAnchor)

/-- PRIMARY SPEC
When the last compaction has a distinct identifier and finds its anchor in the earlier
active branch, the visible history keeps the compaction, eligible entries from the first
matching anchor, and the later entries, with removals from context edits applied.
-/
def sessionContextEdits : Prop :=
  type_of% (@LeanPi.Session.visibleEntries_split)

end Specs.SessionHistory
