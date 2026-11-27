import Lean
import Main
import LeanPi.Agent
import LeanPi.AgentPrint
import LeanPi.AuditCanary
import LeanPi.Auth
import LeanPi.Compat
import LeanPi.Compat.Json
import LeanPi.Curl
import LeanPi.Extension
import LeanPi.Extensions
import LeanPi.FileIO
import LeanPi.Frontmatter
import LeanPi.Guard
import LeanPi.Interactive
import LeanPi.InteractiveCatalog
import LeanPi.InteractiveCompaction
import LeanPi.InteractiveFixture
import LeanPi.InteractiveModels
import LeanPi.InteractiveProvider
import LeanPi.JsonMode
import LeanPi.JsonModeEvents
import LeanPi.OAuth
import LeanPi.PackageSource
import LeanPi.Packages
import LeanPi.Powerline
import LeanPi.Prompt
import LeanPi.Providers.Anthropic
import LeanPi.Providers.HttpStream
import LeanPi.Providers.OpenAIChat
import LeanPi.Providers.OpenAICodex
import LeanPi.Resources
import LeanPi.Rpc
import LeanPi.RpcSession
import LeanPi.RpcViews
import LeanPi.Session
import LeanPi.Settings
import LeanPi.Skills
import LeanPi.Sse
import LeanPi.Templates
import LeanPi.Terminal
import LeanPi.Tools
import LeanPi.Tools.Bash
import LeanPi.Tools.Definitions
import LeanPi.Tools.Edit
import LeanPi.Tools.Files
import LeanPi.Tui.Completion
import LeanPi.Tui.Config
import LeanPi.Tui.Editor
import LeanPi.Tui.Input
import LeanPi.Tui.Renderer
import LeanPi.Tui.Theme
import LeanPi.Tui.View
import LeanPi.Types
import LeanPi.Verified

/-!
# LeanPi root module and constructor audit

`lake build LeanPi` builds every module, including `Main`, and runs the audit below.
`leanpi` itself never imports this module, so `Lean`'s elaborator stays out of the
binary.

A witness type proves that a check ran: its constructor is `private`, so only its own
module can build one. `private` alone is not enough, because the `constructor`
tactic, generated wrappers such as `mk._flat_ctor`, `opaque` and foreign-function
declarations can all produce a value without naming the constructor in another
module's source. The audit therefore works on elaborated terms:

1. It scans every constant whose defining module is outside `Init`, `Std`, `Lean`
   and `Lake` (so every `LeanPi.*` module, `Main` and this file), private ones
   included, and reads `opaque` bodies too.
2. For each witness it computes the constructor-like constants: the constructor,
   then every scanned constant that returns the witness and refers to a
   constructor-like constant, except the allowed minters.
3. The constants that refer to a constructor-like constant must be exactly the
   pinned list: the allowed minters plus the generated constants. Names are pinned
   exactly, never by prefix.
4. No scanned constant without a checkable body (a postulate, an `opaque` or foreign
   declaration, or one with a substituted implementation) may mention a witness type
   in its type, directly or through scanned definitions such as `abbrev` aliases. For a
   foreign declaration the walk also enters the fields of scanned inductive types, since
   foreign code can fill them with anything.
5. The foreign declarations must be exactly the pinned list, each with its type as
   printed. Foreign code can return any value, and a type that never mentions a
   witness can still deliver one: through a type parameter, as `IO α` in
   `opaque f {α : Type} : IO α`, a type-valued field, or a writable reference. So a
   person reviews each new or changed signature when pinning it.
6. Every substituted implementation must be a scanned constant, so the rules here
   check it too.
7. No scanned constant may be marked `isUnsafe`, except the implementation Lean
   generates for an inductive type's `ctorIdx`. Both it and `ctorIdx` itself must be
   exactly what Lean generates, so that the compiled code agrees with the checked
   body. Such code can produce a value of any type, for example with `unsafeCast`.
8. No scanned constant may use a postulate other than `propext`, `Classical.choice`
   and `Quot.sound` in its type or value. `sorryAx`, which a missing proof elaborates
   to, can produce a value of any type, a witness included, without the constructor.
9. `Main` must be loaded, so that removing `import Main` cannot hide it.

A Lean upgrade can rename generated constants. The build then fails and prints the
observed set; review it and re-pin.
-/

open Lean Meta

namespace LeanPi.Audit

/-- A witness type, the constants allowed to mint it, and the generated constants that
also refer to its constructor. Names are compared as printed by `Name.toString`. -/
structure Witness where
  type : Name
  minters : List String
  generated : List String

/-- Every witness type in the code base. -/
def witnesses : List Witness := [
  { type := ``LeanPi.AuditCanary
    minters := ["LeanPi.AuditCanary.mint"]
    generated := [
      "LeanPi.AuditCanary.casesOn", "LeanPi.AuditCanary.rec", "LeanPi.AuditCanary.recOn",
      "_private.LeanPi.AuditCanary.0.LeanPi.AuditCanary.mk._flat_ctor",
      "_private.LeanPi.AuditCanary.0.LeanPi.AuditCanary.mk.sizeOf_spec"] },
  { type := ``LeanPi.Guard.Permit
    minters := ["LeanPi.Guard.authorizeCall"]
    generated := [
      "LeanPi.Guard.Permit.casesOn", "LeanPi.Guard.Permit.rec", "LeanPi.Guard.Permit.recOn",
      "_private.LeanPi.Guard.0.LeanPi.Guard.Permit.mk._flat_ctor",
      "_private.LeanPi.Guard.0.LeanPi.Guard.Permit.mk.sizeOf_spec"] },
  { type := ``LeanPi.Settings.ProjectAccess
    minters := ["_private.LeanPi.Settings.0.LeanPi.Settings.mintAccess"]
    generated := [
      "LeanPi.Settings.ProjectAccess.casesOn", "LeanPi.Settings.ProjectAccess.rec",
      "LeanPi.Settings.ProjectAccess.recOn",
      "_private.LeanPi.Settings.0.LeanPi.Settings.ProjectAccess.mk._flat_ctor",
      "_private.LeanPi.Settings.0.LeanPi.Settings.ProjectAccess.mk.inj",
      "_private.LeanPi.Settings.0.LeanPi.Settings.ProjectAccess.mk.injEq",
      "_private.LeanPi.Settings.0.LeanPi.Settings.ProjectAccess.mk.noConfusion",
      "_private.LeanPi.Settings.0.LeanPi.Settings.ProjectAccess.mk.sizeOf_spec"] },
  { type := ``LeanPi.Auth.CheckedSplice
    minters := ["LeanPi.Auth.checkSplice"]
    generated := [
      "LeanPi.Auth.CheckedSplice.casesOn", "LeanPi.Auth.CheckedSplice.rec",
      "LeanPi.Auth.CheckedSplice.recOn",
      "_private.LeanPi.Auth.0.LeanPi.Auth.CheckedSplice.mk._flat_ctor",
      "_private.LeanPi.Auth.0.LeanPi.Auth.CheckedSplice.mk.inj",
      "_private.LeanPi.Auth.0.LeanPi.Auth.CheckedSplice.mk.injEq",
      "_private.LeanPi.Auth.0.LeanPi.Auth.CheckedSplice.mk.noConfusion",
      "_private.LeanPi.Auth.0.LeanPi.Auth.CheckedSplice.mk.sizeOf_spec"] }
]

/-- Every foreign declaration, with its type as printed. Review a new or changed
signature before pinning it: it must not be able to return a witness. -/
def foreign : List String := [
  "LeanPi.Curl.abort : LeanPi.Curl.Request → IO Unit",
  "LeanPi.Curl.close : LeanPi.Curl.Request → IO Unit",
  "LeanPi.Curl.headers : LeanPi.Curl.Request → IO ByteArray",
  "LeanPi.Curl.status : LeanPi.Curl.Request → IO Nat",
  "LeanPi.FileIO.appendSession : String → LeanPi.FileIO.FileIdentity → ByteArray → ByteArray → Option Nat → IO Unit",
  "LeanPi.FileIO.createSession : String → ByteArray → IO LeanPi.FileIO.FileIdentity",
  "LeanPi.FileIO.readRegular : String → IO (LeanPi.FileIO.FileIdentity × ByteArray)",
  "LeanPi.FileIO.writeInPlace : String → ByteArray → Option (LeanPi.FileIO.FileIdentity × ByteArray) → IO Unit",
  "LeanPi.curlVersion : Unit → IO String",
  "_private.LeanPi.Curl.0.LeanPi.Curl.nextRaw : LeanPi.Curl.Request → UInt32 → IO (Option ByteArray)",
  "_private.LeanPi.Curl.0.LeanPi.Curl.openRaw : String → String → Array String → ByteArray → IO LeanPi.Curl.Request",
  "_private.LeanPi.Frontmatter.0.LeanPi.Frontmatter.yamlFields : String → IO (Array (String × String × Nat))",
  "_private.LeanPi.Resources.0.LeanPi.Resources.matchComponent : String → String → Bool",
  "_private.LeanPi.Rpc.0.LeanPi.Rpc.readStdin : Unit → IO (Option ByteArray)",
  "_private.LeanPi.Terminal.0.LeanPi.Terminal.catchSignals : Unit → IO Unit",
  "_private.LeanPi.Terminal.0.LeanPi.Terminal.readByte : UInt32 → IO UInt32",
  "_private.LeanPi.Terminal.0.LeanPi.Terminal.restoreSignals : Unit → IO Unit",
  "_private.LeanPi.Terminal.0.LeanPi.Terminal.restoreTerminal : Unit → IO Unit",
  "_private.LeanPi.Terminal.0.LeanPi.Terminal.saveTerminal : Unit → IO Unit",
  "_private.LeanPi.Terminal.0.LeanPi.Terminal.signalExitCode : Unit → BaseIO UInt32",
  "_private.LeanPi.Terminal.0.LeanPi.Terminal.signalPending : Unit → BaseIO Bool",
  "_private.LeanPi.Tools.Bash.0.LeanPi.Tools.killGroup : UInt32 → Bool → IO Unit",
  "_private.LeanPi.Tools.Bash.0.LeanPi.Tools.readPipe : IO.FS.Handle → IO (Option ByteArray)",
  "_private.LeanPi.Tools.Edit.0.LeanPi.Tools.nfkc : String → IO ByteArray",
  "_private.LeanPi.Tui.Input.0.LeanPi.Tui.Input.catchSignals : Unit → IO Unit",
  "_private.LeanPi.Tui.Input.0.LeanPi.Tui.Input.geometry : Bool → BaseIO UInt32",
  "_private.LeanPi.Tui.Input.0.LeanPi.Tui.Input.readByte : UInt32 → IO UInt32",
  "_private.LeanPi.Tui.Input.0.LeanPi.Tui.Input.restoreSignals : Unit → IO Unit",
  "_private.LeanPi.Tui.Input.0.LeanPi.Tui.Input.restoreTerminal : Unit → IO Unit",
  "_private.LeanPi.Tui.Input.0.LeanPi.Tui.Input.saveTerminal : Unit → IO Unit",
  "_private.LeanPi.Tui.Input.0.LeanPi.Tui.Input.unwatchResize : Unit → IO Unit",
  "_private.LeanPi.Tui.Input.0.LeanPi.Tui.Input.watchResize : Unit → IO Unit",
  "_private.LeanPi.Tui.Renderer.0.LeanPi.Tui.Renderer.nativeWidth : UInt32 → UInt32"]

private def excludedRoots : List Name := [`Init, `Std, `Lean, `Lake]

/-- Whether `name` is defined in this module or in a module outside the excluded roots. -/
private def inScope (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => true
  | some idx =>
    let mod := env.header.moduleNames[idx.toNat]!
    !excludedRoots.any (·.isPrefixOf mod)

/-- Whether the type or the value (opaque bodies included) of `info` refers to `targets`. -/
private def refersTo (info : ConstantInfo) (targets : NameSet) : Bool :=
  let hit (e : Expr) := e.getUsedConstants.any targets.contains
  hit info.type || (info.value? (allowOpaque := true)).any hit

/-- Whether `e` mentions `type`, directly or through the bodies of scanned definitions
it uses, such as an `abbrev` alias, at any depth. With `fields`, the walk also enters the
constructors of scanned inductive types, such as a structure's fields. Fails closed if
the walk runs long. -/
private def mentions (env : Environment) (type : Name) (e : Expr) (fields := false) :
    Bool := Id.run do
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  for _ in [0:100000] do
    match todo with
    | [] => return false
    | name :: rest =>
      todo := rest
      if name == type then return true
      unless seen.contains name do
        seen := seen.insert name
        if inScope env name then
          match env.find? name with
          | some (.defnInfo d) => todo := d.value.getUsedConstants.toList ++ todo
          | some (.inductInfo i) =>
            if fields then
              for ctor in i.ctors do
                if let some c := env.find? ctor then
                  todo := c.type.getUsedConstants.toList ++ todo
          | _ => pure ()
  return true

private def returns (info : ConstantInfo) (type : Name) : Bool :=
  info.type.getForallBody.getAppFn.constName? == some type

/-- The postulates that verified code may use: Lean's three standard ones. -/
private def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `name` is a postulate other than the standard ones, such as `sorryAx`. -/
private def otherPostulate (env : Environment) (name : Name) : Bool :=
  match env.find? name with
  | some (.axiomInfo _) => !standardAxioms.contains name
  | _ => false

/-- The value Lean generates for `I.ctorIdx` (`Lean.mkCtorIdx`): `casesOn` returning
each constructor's index. Rebuilt here to compare with the declared one. -/
private def canonicalCtorIdx (ind : InductiveVal) : MetaM Expr := do
  let us := ind.levelParams.map mkLevelParam
  forallBoundedTelescope ind.type (ind.numParams + ind.numIndices) fun xs _ => do
    let params := xs.extract 0 ind.numParams
    let indices := xs.extract ind.numParams xs.size
    withLocalDeclD `x (mkAppN (mkConst ind.name us) xs) fun x => do
      let motive ← mkLambdaFVars (indices.push x) (mkConst ``Nat)
      let mut value := mkAppN (mkConst (mkCasesOnName ind.name) (.one :: us)) params
      value := mkApp (mkAppN (mkApp value motive) indices) x
      for c in ind.ctors do
        let ctor ← getConstInfoCtor c
        let ctorType ← instantiateForall ctor.type params
        value := mkApp value (← forallBoundedTelescope ctorType ctor.numFields fun ys _ =>
          mkLambdaFVars ys (mkRawNatLit ctor.cidx))
      mkLambdaFVars (xs.push x) value

/-- Whether `info` is the implementation Lean generates for an inductive type `I`'s
`I.ctorIdx`, which is marked `isUnsafe`. Both `I.ctorIdx` and `I.ctorIdx._impl` must be
exactly what Lean generates, so the compiled tag read agrees with the checked body. -/
private def generatedImpl (env : Environment) (name : Name) (info : ConstantInfo) :
    MetaM Bool := do
  let .str (.str indName "ctorIdx") "_impl" := name | return false
  let some (.inductInfo ind) := env.find? indName | return false
  let some ctorIdx := env.find? (.str indName "ctorIdx") | return false
  unless ind.numCtors != 1 && Compiler.getImplementedBy? env ctorIdx.name == some name &&
      ctorIdx.type == info.type && ctorIdx.value? == some (← canonicalCtorIdx ind) do
    return false
  let impl ← forallTelescope info.type fun args _ => do
    let discr := args[args.size - 1]!
    let indType ← inferType discr
    -- An unchecked name: Lean 4.35 has no `getObjTagNat` and generates no `_impl`.
    mkLambdaFVars args (mkApp2 (mkConst `getObjTagNat [← getLevel indType]) indType discr)
  return info.value? == some impl

/-- Whether `info` has no checkable body: a postulate, an `opaque` or foreign
declaration, or one with a substituted implementation. -/
private def opaqueLike (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  match info with
  | .axiomInfo _ | .opaqueInfo _ => true
  | _ => isExtern env name || (Compiler.getImplementedBy? env name).isSome

/-- `type` as printed, on one line. -/
private def printed (type : Expr) : MetaM String := do
  let words := ((toString (← ppExpr type)).replace "\n" " ").splitOn " "
  return " ".intercalate (words.filter (!·.isEmpty))

private def sorted (names : List String) : List String :=
  (names.toArray.qsort (· < ·)).toList

/-- Check every witness; throw an error that lists every deviation. -/
def run : CoreM Unit := do
  let env ← getEnv
  let scanned := env.constants.toList.filter fun (name, _) => inScope env name
  let mut problems : Array String := #[]
  unless env.header.moduleNames.contains `Main do
    problems := problems.push "Main is not imported, so the audit cannot see it"
  for w in witnesses do
    let some (.inductInfo ind) := env.find? w.type
      | problems := problems.push s!"{w.type}: not an inductive type"; continue
    let minters := w.minters
    let mut ctorLike : NameSet := ind.ctors.foldl NameSet.insert {}
    -- Close under "returns the witness and refers to a constructor-like constant".
    for _ in [0:scanned.length] do
      let before := ctorLike.size
      for (name, info) in scanned do
        unless ctorLike.contains name || minters.contains name.toString do
          if returns info w.type && refersTo info ctorLike then
            ctorLike := ctorLike.insert name
      if ctorLike.size == before then break
    let observed := sorted <| scanned.filterMap fun (name, info) =>
      if refersTo info ctorLike then some name.toString else none
    let expected := sorted (minters ++ w.generated)
    if observed != expected then
      let extra := observed.filter (!expected.contains ·)
      let missing := expected.filter (!observed.contains ·)
      problems := problems.push
        s!"{w.type}: constructor referrers differ from the pinned list\n  unexpected: {extra}\n  missing: {missing}\n  observed: {observed}"
    for (name, info) in scanned do
      if opaqueLike env name info &&
          mentions env w.type info.type (fields := isExtern env name) then
        problems := problems.push s!"{w.type}: {name} has no checkable body (postulate, opaque, foreign or substituted implementation) and its type mentions the witness"
  let mut foreignSeen := #[]
  for (name, info) in scanned do
    if isExtern env name then
      foreignSeen := foreignSeen.push s!"{name} : {← (printed info.type).run'}"
    if let some impl := Compiler.getImplementedBy? env name then
      unless inScope env impl do
        problems := problems.push s!"{name} is implemented by {impl}, which the audit does not scan"
    if info.isUnsafe && !(← (generatedImpl env name info).run') then
      problems := problems.push s!"{name} is marked isUnsafe, and such code can produce a value of any type"
    let used := info.type.getUsedConstants ++
      ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    for target in used.filter (otherPostulate env) do
      problems := problems.push s!"{name} uses {target}, which can produce a value of any type"
  let foreignObserved := sorted foreignSeen.toList
  let foreignExpected := sorted foreign
  if foreignObserved != foreignExpected then
    let extra := foreignObserved.filter (!foreignExpected.contains ·)
    let missing := foreignExpected.filter (!foreignObserved.contains ·)
    problems := problems.push
      s!"foreign declarations differ from the pinned list\n  unexpected: {extra}\n  missing: {missing}"
  unless problems.isEmpty do
    throwError "constructor audit failed:\n{"\n".intercalate problems.toList}"

end LeanPi.Audit

#eval LeanPi.Audit.run
