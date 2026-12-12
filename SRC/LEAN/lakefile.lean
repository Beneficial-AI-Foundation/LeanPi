import Lake
open Lake DSL

private def releaseRoot : Option String := run_io IO.getEnv "LEANPI_RELEASE_ROOT"
private def releaseToolchain : Option String := run_io IO.getEnv "LEANPI_RELEASE_TOOLCHAIN"
private def releaseSdk : Option String := run_io IO.getEnv "LEANPI_RELEASE_SDK"
private def releaseYaml : Option String := run_io IO.getEnv "LEANPI_RELEASE_YAML"

private def releaseCArgs : Array String :=
  match releaseRoot with
  | none => #[]
  | some root =>
    #["-g0", "-ffile-prefix-map=" ++ root ++ "=/build"] ++
      releaseToolchain.toArray.map (fun path => "-ffile-prefix-map=" ++ path ++ "=/lean")

private def linuxLibDir : String :=
  let arch := if System.Platform.target.startsWith "aarch64" then "aarch64" else "x86_64"
  "/usr/lib/" ++ arch ++ "-linux-gnu"

private def yamlLinkArgs : Array String :=
  match releaseYaml with
  | some yamlPrefix => #[yamlPrefix ++ "/lib/libyaml.a"]
  | none => if System.Platform.isOSX then #["-L/opt/homebrew/lib", "-lyaml"] else #[linuxLibDir ++ "/libyaml.so"]

package LeanPi where
  moreLeancArgs := releaseCArgs
  moreLinkArgs := yamlLinkArgs

-- Only the model checks and proofs import Veil.
require veil from git "https://github.com/verse-lab/veil.git" @ "v4.35.0"

lean_lib LeanPiCode where
  roots := #[`CODE.LeanPi]

/-- Predicates used to state the theorems about the executable. -/
lean_lib LeanPiRuntimeSpecs where
  roots := #[`SPEC.LeanPiSpec.Definitions.Runtime]
  globs := #[.submodules `SPEC.LeanPiSpec.Definitions.Runtime]

/-- The executable's proofs and axiom and forgery checks. -/
lean_lib LeanPiProofs where
  roots := #[`PROOF.LeanPiProofs.Code]
  globs := #[.submodules `PROOF.LeanPiProofs.Code]

-- The audit covers the executable's module. Check the entry file without importing it.
target checkCliRoot pkg : Unit := do
  let source ← inputTextFile (pkg.dir / "CODE" / "App.lean")
  source.mapM fun path => do
    unless (← IO.FS.readFile path).trimAsciiEnd == "import CODE.LeanPi.Main".toSlice do
      error "CODE/App.lean must contain only the import of CODE.LeanPi.Main"

/-- Constructor audit of the implementation, code proofs and their predicates. -/
@[default_target]
lean_lib LeanPiVerification where
  roots := #[`PROOF.LeanPiProofs.Audit.ConstructorAudit]
  needs := #[checkCliRoot]

/-- The specification root and the model checks. -/
lean_lib LeanPiSpecifications where
  roots := #[`SPEC.LeanPiSpec]
  globs := #[.one `SPEC.LeanPiSpec, .submodules `SPEC.LeanPiSpec.Definitions.Models,
    .submodules `SPEC.LeanPiSpec.Definitions.CheckedModels,
    .one `SPEC.LeanPiSpec.SECONDARY_SPECS.Session, .one `SPEC.LeanPiSpec.SECONDARY_SPECS.PromptAdmission,
    .submodules `SPEC.LeanPiSpec.SPECS_FOR_HUMANS]

/-- The proof root, including the model refinement and claim proofs. -/
lean_lib LeanPiRefinements where
  roots := #[`PROOF.LeanPiProofs]
  globs := #[.one `PROOF.LeanPiProofs, .submodules `PROOF.LeanPiProofs.Models,
    .submodules `PROOF.LeanPiProofs.Claims]

/-- Build the implementation and run the constructor audit. -/
target LeanPi : Unit :=
  LeanPiVerification.fetch

/-- Build the CLI module and its original build-time checks. -/
target LeanPiMain pkg : Unit := do
  let main ← (`+CODE.LeanPi.Main:olean : PartialBuildKey).fetchIn pkg
  let checks ← (`+PROOF.LeanPiProofs.Code.Verified:olean : PartialBuildKey).fetchIn pkg
  return main.mix checks

/-- Build the model checks and their refinement and claim proofs. -/
target LeanPiSpec : Unit := do
  let specs ← LeanPiSpecifications.fetch
  return specs.mix (← LeanPiRefinements.fetch)

/-- Build the proofs, refinements and executable audits. -/
target LeanPiAllProofs : Unit := do
  let code ← LeanPiProofs.fetch
  let models ← LeanPiRefinements.fetch
  return code.mix (models.mix (← LeanPiVerification.fetch))

/-- Slow specification checks, built only on request. -/
lean_lib LeanPiSpecSlow where
  roots := #[`SPEC.LeanPiSpec.SECONDARY_SPECS.Slow]
  globs := #[.submodules `SPEC.LeanPiSpec.SECONDARY_SPECS.Slow]

target shim.o pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "shim.c"
  let o := pkg.buildDir / "c" / "shim.o"
  let sdk := "/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk"
  let inc := (← getLeanIncludeDir).toString
  let sdkArgs := match releaseSdk with
    | some path => #["-isysroot", path]
    | none => if System.Platform.isOSX then #["-I", sdk ++ "/usr/include"] else #[]
  buildO o src (#["-I", inc, "-fPIC"] ++ sdkArgs ++ releaseCArgs) #[] "clang"

target tui.o pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "tui.c"
  let o := pkg.buildDir / "c" / "tui.o"
  let inc := (← getLeanIncludeDir).toString
  buildO o src (#["-I", inc, "-fPIC"] ++ releaseCArgs) #[] "clang"

target frontmatter.o pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "frontmatter.c"
  let o := pkg.buildDir / "c" / "frontmatter.o"
  let inc := (← getLeanIncludeDir).toString
  let yamlIncludes := match releaseYaml with
    | some yamlPrefix => #["-I", yamlPrefix ++ "/include"]
    | none => if System.Platform.isOSX then #["-I/opt/homebrew/include", "-I/usr/local/include"] else #[]
  buildO o src (#["-I", inc, "-fPIC"] ++ yamlIncludes ++ releaseCArgs) #[] "clang"

extern_lib libleanpishim pkg := do
  let o ← shim.o.fetch
  let tui ← tui.o.fetch
  let frontmatter ← frontmatter.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanpishim") #[o, tui, frontmatter]

-- Lean's bundled linker cannot read the macOS 27 SDK stubs ("unknown target arm64e.x1"), so link against the macOS 26 SDK.
private def sdk26 : String := "/Library/Developer/CommandLineTools/SDKs/MacOSX26.sdk"

private def curlLinkArgs : Array String :=
  if !System.Platform.isOSX then
    #[linuxLibDir ++ "/libcurl.so", linuxLibDir ++ "/libutf8proc.so"]
  else
    let sdk := releaseSdk.getD sdk26
    let platformArgs := match releaseSdk with
      | some path => #["-isysroot", path, "-mmacosx-version-min=14.0"]
      | none => #[]
    #["-L" ++ sdk ++ "/usr/lib", "-lcurl",
      "-F" ++ sdk ++ "/System/Library/Frameworks", "-framework", "CoreFoundation"] ++ platformArgs

@[default_target]
lean_exe leanpi where
  root := `CODE.App
  needs := #[`+PROOF.LeanPiProofs.Code.Verified:olean, checkCliRoot]
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-tests» where
  root := `Tests.Tests
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-tui-tests» where
  root := `Tests.TuiTests
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-agent-tests» where
  root := `Tests.AgentTests
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-oauth-tests» where
  root := `Tests.OAuthTests
  moreLinkArgs := curlLinkArgs

lean_exe «leanpi-resource-tests» where
  root := `Tests.ResourceTests
  moreLinkArgs := curlLinkArgs

-- These commands elaborate the audit drivers with the inputs from the shell checks.
private def runAudit (file : String) : ScriptM ExitCode := do
  let project ← IO.FS.realPath (← getRootPackage).dir
  let audit := project / "PROOF" / "LeanPiProofs" / "Audit" / file
  let args ← runBuild <| prepareLeanCommand audit
  let child ← IO.Process.spawn { args with cwd := project / ".." / ".." }
  child.wait

script «check-smt-trust» do
  runAudit "CheckSmtTrust.lean"

script «check-stage-d» do
  runAudit "CheckStageD.lean"

script «check-mutants» do
  runAudit "CheckMutants.lean"

script «read-model-checks» do
  runAudit "ReadModelChecks.lean"

script «spec-dependencies» do
  runAudit "SpecDependencies.lean"
