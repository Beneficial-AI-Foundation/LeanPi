import Lake
open Lake DSL

package LeanPi where
  moreLinkArgs := #["-L/opt/homebrew/lib", "-lyaml"]

-- Veil (transition systems, SMT-checked invariants, model checking) is used only by the
-- `LeanPiSpec` library. `Main` and the `LeanPi` modules never import it, so the `leanpi`
-- binary does not depend on it.
require veil from git "https://github.com/verse-lab/veil.git" @ "v4.35.0"

lean_lib LeanPi where
  srcDir := "src/lean/Code"

-- Makes `Main` importable, so the root module `LeanPi` can audit it.
lean_lib LeanPiMain where
  srcDir := "src/lean/Code"
  roots := #[`Main]

/-- Proofs and build-time checks of the executable's Lean code. -/
lean_lib LeanPiProofs where
  srcDir := "src/lean"
  roots := #[`Proofs.Code]
  globs := #[.submodules `Proofs.Code]

/-- Predicates used to state the theorems about the executable. -/
lean_lib LeanPiRuntimeSpecs where
  srcDir := "src/lean"
  roots := #[`Specs.SecondarySpecs.Runtime]
  globs := #[.submodules `Specs.SecondarySpecs.Runtime]

/-- Veil specifications and their refinement proofs. Build with `lake build LeanPiSpec`. -/
lean_lib LeanPiSpec where
  srcDir := "src/lean"
  roots := #[`Specs.SecondarySpecs.Models, `Specs.SecondarySpecs.Session,
    `Specs.SpecsForHumans, `Proofs.Models, `Proofs.Claims]
  globs := #[.submodules `Specs.SecondarySpecs.Models, .one `Specs.SecondarySpecs.Session,
    .submodules `Specs.SpecsForHumans,
    .submodules `Proofs.Models, .submodules `Proofs.Claims]

/-- Slow specification checks, built only on request: `lake build LeanPiSpecSlow`. -/
lean_lib LeanPiSpecSlow where
  srcDir := "src/lean"
  roots := #[`Specs.SecondarySpecs.Slow]
  globs := #[.submodules `Specs.SecondarySpecs.Slow]

target shim.o pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "src" / "c" / "shim.c"
  let o := pkg.buildDir / "c" / "shim.o"
  let sdk := "/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk"
  let inc := (← getLeanIncludeDir).toString
  buildO o src #["-I", inc, "-I", sdk ++ "/usr/include", "-fPIC"] #[] "clang"

target tui.o pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "src" / "c" / "tui.c"
  let o := pkg.buildDir / "c" / "tui.o"
  let inc := (← getLeanIncludeDir).toString
  buildO o src #["-I", inc, "-fPIC"] #[] "clang"

target frontmatter.o pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "src" / "c" / "frontmatter.c"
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
  srcDir := "src/lean/Code"
  root := `Main
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-tests» where
  srcDir := "src/lean/Tests"
  root := `Tests
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-tui-tests» where
  srcDir := "src/lean/Tests"
  root := `TuiTests
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-agent-tests» where
  srcDir := "src/lean/Tests"
  root := `AgentTests
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-oauth-tests» where
  srcDir := "src/lean/Tests"
  root := `OAuthTests
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-resource-tests» where
  srcDir := "src/lean/Tests"
  root := `ResourceTests
  moreLinkArgs := curlLinkArgs
