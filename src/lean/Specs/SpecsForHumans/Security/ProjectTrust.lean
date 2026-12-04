import LeanPi.Settings

namespace Specs.ProjectTrust

universe u

/-- PRIMARY SPEC
When the project lacks trust approval, the project settings selector returns no project inputs
even if reading its settings failed.
-/
def untrustedProjectInputs : Prop :=
  type_of% (@LeanPi.Settings.projectInputs_untrusted.{u})

/-- PRIMARY SPEC
An untrusted project cannot obtain the access value used by the project settings loader.
-/
def untrustedProjectAccess : Prop :=
  type_of% (@LeanPi.Settings.mintAccess_untrusted.{u})

end Specs.ProjectTrust
