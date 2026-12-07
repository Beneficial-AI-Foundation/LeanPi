import LeanPi.Session

namespace Specs.SessionHistory

/-- PRIMARY SPEC
Suppose the latest conversation summary on the active branch has an ID different from every
earlier entry. Suppose also that the first-kept ID it names matches an earlier entry on that
branch. Then visible history selects entries in this order: the summary entry, the eligible
entries from the first match up to the summary (neither system messages nor earlier
summaries), and every entry after the summary. Visible history then drops an entry if and
only if the last selected history edit targeting its ID gives it a null (removal)
replacement.
-/
def sessionContextEdits : Prop :=
  type_of% (@LeanPi.Session.visibleEntries_split)

/-- PRIMARY SPEC
A conversation summary entry summarizes earlier history and names the ID of the first entry
to keep. Suppose the latest summary on the active branch has an ID different from every
earlier entry. If no earlier entry on that branch has that named ID, history selection
(before LeanPi applies history edits) returns only that summary entry followed by the
entries after it.
-/
def sessionCompactionWithoutAnchor : Prop :=
  type_of% (@LeanPi.Session.projectEntries_noAnchor)

/-- PRIMARY SPEC
A conversation session is valid when every entry has a unique, nonempty ID and every present
parent ID points to an earlier entry. Its ID lookup table must also hold exactly the listed
entries under their own IDs. If a session is already valid, adding an entry successfully
produces another valid session.
-/
def sessionTreeAfterInsert : Prop :=
  type_of% (@LeanPi.Session.insert_wellFormed)

/-- PRIMARY SPEC
LeanPi builds the active conversation branch by following parent links back from the current
entry. That walk takes at most one more step than the number of entries in the session.
Suppose every entry has a unique, nonempty ID, every present parent ID points to an earlier
entry, and ID lookup matches the listed entries. Then giving that walk extra steps returns
the exact same list of entries.
-/
def sessionBranchBound : Prop :=
  type_of% (@LeanPi.Session.activeEntries_fuel)

end Specs.SessionHistory
