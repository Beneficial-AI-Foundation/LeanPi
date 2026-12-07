import LeanPi.Auth

namespace Specs.CredentialEntries

/-- PRIMARY SPEC
Take two parsed lists of credential entries, where each entry holds a decoded key, its raw key
text, and its raw value text. Suppose every key in either list, except the selected provider,
maps by first-match lookup to the same raw key and value text in both lists. Then first-match
lookup agrees between both lists for every key other than the selected provider, including keys
absent from both lists. This theorem covers only that key check on parsed entry lists. JSON
parsing and file-level byte checks are outside this theorem.
-/
def otherCredentialEntries : Prop :=
  type_of% (@LeanPi.Auth.siblings_of_check)

end Specs.CredentialEntries
