import LeanPi.PackageSource

namespace Specs.PackageSources

/-- PRIMARY SPEC
If the package-source parser returns a Git source, each segment of its managed path is nonempty and
differs from `.` and `..`. It contains no slash, backslash, NUL, space, tab, carriage return, or
newline, and none of the sequences `%2e`, `%2f`, `%5c`, or `%00`, in either letter case. The
managed path equals those segments joined with `/`. Its
repository URL starts with `https://`, `http://`, `ssh://`, `git://`, `file://`, or `git@`, and
any revision does not start with a hyphen. If the parser returns an npm source, its spec string
is nonempty and does not start with a hyphen. This theorem checks only the parsed strings for
Git and npm sources. It makes no claim about local path sources or symlinks on disk.
-/
def parsedPackageSource : Prop :=
  type_of% (@LeanPi.PackageSource.parse_safe)

end Specs.PackageSources
