import CODE.LeanPi.Settings

namespace Specs.ProjectTrust

universe u

/-! Which project inputs can affect resolved settings and resource roots. -/

/-- PRIMARY SPEC
When the project trust flag is false, the helper that selects project inputs succeeds and
returns neither a project folder nor project settings. It still succeeds with no project
inputs even if reading the project settings failed.
-/
def untrustedProjectInputs : Prop :=
  type_of% (@LeanPi.Settings.projectInputs_untrusted.{u})

/-- PRIMARY SPEC
When the project trust flag is false, the function that creates project-access permission
succeeds and returns no permission value. This holds for any project folder path or raw
settings input, even if reading the settings failed. This proof covers only that function. A
separate code audit checks that no other code creates project-access permission.
-/
def untrustedProjectAccess : Prop :=
  type_of% (@LeanPi.Settings.mintAccess_untrusted.{u})

end Specs.ProjectTrust
