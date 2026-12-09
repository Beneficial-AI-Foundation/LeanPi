import CODE.LeanPi.Auth

namespace Specs.CredentialEntries

/-! Preserving other provider entries during a checked credential update. -/

/-- PRIMARY SPEC
Take two parsed lists of credential entries, where each entry holds a decoded provider name,
its raw key text, and its raw value text. Suppose every name in either list, except the
selected provider, maps by first-match lookup to the same raw key text and value text in
both lists. Then first-match lookup gives the same result in both lists for every provider
name other than the selected one, including names absent from both lists. This proof covers
only that check on parsed entry lists. Parsing the credentials file (JSON) and checking raw
file bytes on disk are outside this proof.
-/
def otherCredentialEntries : Prop :=
  type_of% (@LeanPi.Auth.siblings_of_check)

end Specs.CredentialEntries
