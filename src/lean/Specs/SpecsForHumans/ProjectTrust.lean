import LeanPi.Settings

namespace Specs.ProjectTrust

universe u

/-- PRIMARY SPEC
When the project trust flag is false, the project-input selector succeeds and returns neither
a project directory nor project settings. It returns no inputs even if reading the project
settings failed.
-/
def untrustedProjectInputs : Prop :=
  type_of% (@LeanPi.Settings.projectInputs_untrusted.{u})

/-- PRIMARY SPEC
When the project trust flag is false, the project-access builder succeeds and returns no access
token for any project path or raw settings input, even if reading the settings failed. This
theorem covers only that builder function. The constructor audit checks separately that no
other code builds an access token.
-/
def untrustedProjectAccess : Prop :=
  type_of% (@LeanPi.Settings.mintAccess_untrusted.{u})

end Specs.ProjectTrust
