import Lake
open Lake DSL

package LeanPi where
  moreLinkArgs := #["-L/opt/homebrew/lib", "-lyaml"]

lean_lib LeanPi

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

private def curlLinkArgs : Array String :=
  #["-L/Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk/usr/lib", "-lcurl",
    "-F/Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk/System/Library/Frameworks", "-framework", "CoreFoundation"]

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
