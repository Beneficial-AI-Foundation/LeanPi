import CODE.LeanPi.PackageSource

namespace Specs.PackageSources

/-! The shape of accepted Git and npm source text. -/

/-- PRIMARY SPEC
When the package-source reader accepts a Git source, every part of its managed folder path
is nonempty and differs from `.` and `..`. Each part excludes slash, backslash, the null
character, and the ASCII space, tab, carriage return, and line feed. It also excludes `%2e`,
`%2f`, `%5c`, and `%00` regardless of letter case. The managed path is those parts joined
with `/`. The repository address starts with `https://`, `http://`, `ssh://`, `git://`,
`file://`, or `git@`. If a Git revision is supplied, it does not start with a hyphen. For an
accepted npm source, the package text is nonempty and does not start with a hyphen. The
proof covers parsed Git and npm text. Local folder sources and symbolic links on disk are
outside its scope.
-/
def parsedPackageSource : Prop :=
  type_of% (@LeanPi.PackageSource.parse_safe)

end Specs.PackageSources
