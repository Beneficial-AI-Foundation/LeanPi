import LeanPi.PackageSource

namespace Specs.PackageSources

/-- PRIMARY SPEC
A successfully parsed Git package source has valid path segments, a recognized URL prefix,
and no revision beginning with a hyphen. A successfully parsed npm spec string is nonempty and
does not start with a hyphen.
-/
def parsedPackageSource : Prop :=
  type_of% (@LeanPi.PackageSource.parse_safe)

end Specs.PackageSources
