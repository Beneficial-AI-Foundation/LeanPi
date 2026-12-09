import CODE.LeanPi.Session

namespace Specs.Secondary.Session

/-- SECONDARY SPEC
Take the latest compaction summary on the active branch. Its ID must differ from every
earlier entry ID, and the first-kept ID it names must match an earlier entry. The
projection returns the summary first. It then returns entries from the first match
to just before the summary, skipping system messages and older summaries. It adds
every later entry at the end. This projection runs before history edits.
-/
def projectEntriesWithAnchor : Prop := type_of% (@LeanPi.Session.projectEntries_split)

end Specs.Secondary.Session
