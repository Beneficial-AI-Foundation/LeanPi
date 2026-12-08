import CODE.LeanPi.Session

namespace Specs.Secondary.Session

/-- SECONDARY SPEC
The selected suffix before the context edits are applied. The visible-history proof
uses this projection result. -/
def projectEntriesWithAnchor : Prop := type_of% (@LeanPi.Session.projectEntries_split)

end Specs.Secondary.Session
