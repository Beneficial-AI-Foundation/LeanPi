import LeanPi.Session

namespace Specs.SessionHistory

/-- PRIMARY SPEC
A session is well-formed when its entry IDs are nonempty and unique, every parent ID that is
present names an earlier entry, and the ID index contains exactly the listed entries under their
own IDs.
Starting from a well-formed session, a successful insertion produces a well-formed session.
-/
def sessionTreeAfterInsert : Prop :=
  type_of% (@LeanPi.Session.insert_wellFormed)

/-- PRIMARY SPEC
LeanPi builds the active branch by walking parent links from the current leaf, taking at most
one more step than the number of entries in the session. In a well-formed session, giving that
walk extra steps returns the exact same entry list.
-/
def sessionBranchBound : Prop :=
  type_of% (@LeanPi.Session.activeEntries_fuel)

/-- PRIMARY SPEC
A compaction entry summarizes earlier history and names a first-kept anchor entry ID. Suppose
the last compaction on an active branch has an ID distinct from every earlier entry, and no
earlier entry has its anchor ID. Then history projection (before context edits) returns only
that compaction entry followed by the entries after it.
-/
def sessionCompactionWithoutAnchor : Prop :=
  type_of% (@LeanPi.Session.projectEntries_noAnchor)

/-- PRIMARY SPEC
Suppose the last compaction on an active branch has an ID distinct from every earlier entry,
and its anchor ID matches an earlier entry on that branch. Then visible history selects, in
order, the compaction entry, the eligible entries from the first matching anchor up to the
compaction (neither system messages nor earlier compactions), and every entry after the
compaction. Visible history then drops an entry exactly when the last selected context edit
targeting its ID gives it a null replacement.
-/
def sessionContextEdits : Prop :=
  type_of% (@LeanPi.Session.visibleEntries_split)

end Specs.SessionHistory
