import LeanPi.Auth

namespace Specs.CredentialEntries

/-- PRIMARY SPEC
If checking the keys of both versions of a credentials object finds every entry except the
selected provider byte-for-byte equal, the raw lookup of any other provider is unchanged.
-/
def otherCredentialEntries : Prop :=
  type_of% (@LeanPi.Auth.siblings_of_check)

end Specs.CredentialEntries
