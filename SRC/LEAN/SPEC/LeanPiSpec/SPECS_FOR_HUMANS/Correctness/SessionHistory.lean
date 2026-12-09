import CODE.LeanPi.Session

namespace Specs.SessionHistory

/-! Which session records are selected when LeanPi reads a conversation. -/

/-- PRIMARY SPEC
Suppose the latest compaction summary on the active branch has an ID different from every
earlier entry. A compaction summary condenses older conversation history. Suppose also that
the first-kept ID it names matches an earlier entry on that branch. Visible history selects
the compaction summary, then the eligible entries from the first match up to the summary,
then every entry after it. System messages and older compaction summaries are ineligible
before the summary. Visible history then drops an entry exactly when the last selected
history edit targeting its ID omits the replacement or explicitly sets it to null to remove
the entry.
-/
def sessionContextEdits : Prop :=
  type_of% (@LeanPi.Session.visibleEntries_split)

/-- PRIMARY SPEC
A compaction summary condenses older conversation history and names the ID of the first
entry to keep. Suppose the latest compaction summary on the active branch has an ID
different from every earlier entry. If no earlier entry on that branch has the named ID,
history selection before edits returns only that compaction summary and the entries after
it.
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
