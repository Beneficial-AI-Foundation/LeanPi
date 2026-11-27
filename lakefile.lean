import Lake
open Lake DSL

package LeanPi where
  moreLinkArgs := #["-L/opt/homebrew/lib", "-lyaml"]

-- Veil (transition systems, SMT-checked invariants, model checking) is used only by the
-- `LeanPiSpec` library. `Main` and the `LeanPi` modules never import it, so the `leanpi`
-- binary does not depend on it.
require veil from git "https://github.com/verse-lab/veil.git" @ "v4.35.0"

lean_lib LeanPi

-- Makes `Main` importable, so the root module `LeanPi` can audit it.
lean_lib LeanPiMain where
  roots := #[`Main]

/-- Formal specifications checked with Veil. Build with `lake build LeanPiSpec`. -/
lean_lib LeanPiSpec where
  globs := #[.submodules `LeanPiSpec]

/-- Slow specification checks, built only on request: `lake build LeanPiSpecSlow`. -/
lean_lib LeanPiSpecSlow where
  globs := #[.submodules `LeanPiSpecSlow]

target shim.o pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "shim.c"
  let o := pkg.buildDir / "c" / "shim.o"
  let sdk := "/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk"
  let inc := (← getLeanIncludeDir).toString
  buildO o src #["-I", inc, "-I", sdk ++ "/usr/include", "-fPIC"] #[] "clang"

target tui.o pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "tui.c"
  let o := pkg.buildDir / "c" / "tui.o"
  let inc := (← getLeanIncludeDir).toString
  buildO o src #["-I", inc, "-fPIC"] #[] "clang"

target frontmatter.o pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "frontmatter.c"
  let o := pkg.buildDir / "c" / "frontmatter.o"
  let inc := (← getLeanIncludeDir).toString
  buildO o src #["-I", inc, "-I/opt/homebrew/include", "-I/usr/local/include", "-fPIC"] #[] "clang"

extern_lib libleanpishim pkg := do
  let o ← shim.o.fetch
  let tui ← tui.o.fetch
  let frontmatter ← frontmatter.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanpishim") #[o, tui, frontmatter]

-- Lean's bundled linker cannot read the macOS 27 SDK stubs ("unknown target arm64e.x1"), so link against the macOS 26 SDK.
private def sdk26 : String := "/Library/Developer/CommandLineTools/SDKs/MacOSX26.sdk"

private def curlLinkArgs : Array String :=
  #["-L" ++ sdk26 ++ "/usr/lib", "-lcurl",
    "-F" ++ sdk26 ++ "/System/Library/Frameworks", "-framework", "CoreFoundation"]

@[default_target]
lean_exe leanpi where
  root := `Main
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-tests» where
  srcDir := "tests"
  root := `Tests
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-tui-tests» where
  srcDir := "tests"
  root := `TuiTests
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-agent-tests» where
  srcDir := "tests"
  root := `AgentTests
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-oauth-tests» where
  srcDir := "tests"
  root := `OAuthTests
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-resource-tests» where
  srcDir := "tests"
  root := `ResourceTests
  moreLinkArgs := curlLinkArgs
