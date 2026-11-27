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
   in its type, directly or through scanned definitions such as `abbrev` aliases.
5. No scanned foreign declaration, or one with a substituted implementation, may have
   a result type that a type argument could turn into a witness: one that mentions a
   parameter ranging over types, as `IO α` in a foreign `opaque f {α : Type} : IO α`
   does, or that contains a binder over types, as `Option ((α : Type) → α)` does. Its
   own type never mentions the witness. Scanned definitions are unfolded first, so an
   alias such as `abbrev U := Type` hides nothing. A plain `opaque` or `partial def` is
   allowed, since its compiled code is its own checked body.
6. No scanned constant may use a postulate other than `propext`, `Classical.choice`
   and `Quot.sound`, or `unsafeCast`, in its type or value. `sorryAx` and `unsafeCast` can
   produce a value of any type, a witness included, without the constructor.
7. `Main` must be loaded, so that removing `import Main` cannot hide it.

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
it uses, such as an `abbrev` alias, at any depth. Fails closed if the walk runs long. -/
private def mentions (env : Environment) (type : Name) (e : Expr) : Bool := Id.run do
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
          if let some (.defnInfo d) := env.find? name then
            todo := d.value.getUsedConstants.toList ++ todo
  return true

private def returns (info : ConstantInfo) (type : Name) : Bool :=
  info.type.getForallBody.getAppFn.constName? == some type

/-- Whether the closed term `e` contains a binder that ranges over types. -/
private partial def typeBinder (e : Expr) : MetaM Bool := do
  match e with
  | .forallE n d b bi | .lam n d b bi =>
    if (← isTypeFormerType d) || (← typeBinder d) then return true
    withLocalDecl n bi d fun x => typeBinder (b.instantiate1 x)
  | .letE _ _ v b _ => return (← typeBinder v) || (← typeBinder (b.instantiate1 v))
  | .app f a => return (← typeBinder f) || (← typeBinder a)
  | .mdata _ e | .proj _ _ e => typeBinder e
  | _ => return false

/-- Whether some choice of type arguments could make the result of `type` a witness: the
result mentions a parameter that ranges over types, or contains a binder over types.
Scanned definitions are unfolded first. -/
private def typeGenericResult (env : Environment) (type : Expr) : MetaM Bool := do
  forallTelescopeReducing (← deltaExpand type (inScope env)) fun params result => do
    for x in params do
      if (← isTypeFormerType (← inferType x)) && result.containsFVar x.fvarId! then
        return true
    typeBinder result

/-- The postulates that verified code may use: Lean's three standard ones. -/
private def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `name` can produce a value of any type: a postulate other than the standard
ones, such as `sorryAx`, or `unsafeCast`. -/
private def anyValue (env : Environment) (name : Name) : Bool :=
  name == ``unsafeCast || match env.find? name with
    | some (.axiomInfo _) => !standardAxioms.contains name
    | _ => false

/-- Whether the compiled code for `name` is not its checked body: a foreign declaration,
or one with a substituted implementation. -/
private def substituted (env : Environment) (name : Name) : Bool :=
  isExtern env name || (Compiler.getImplementedBy? env name).isSome

/-- Whether `info` has no checkable body: a postulate, an `opaque` or foreign
declaration, or one with a substituted implementation. -/
private def opaqueLike (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  match info with
  | .axiomInfo _ | .opaqueInfo _ => true
  | _ => substituted env name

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
      if opaqueLike env name info && mentions env w.type info.type then
        problems := problems.push s!"{w.type}: {name} has no checkable body (postulate, opaque, foreign or substituted implementation) and its type mentions the witness"
  for (name, info) in scanned do
    if substituted env name && (← (typeGenericResult env info.type).run') then
      problems := problems.push s!"{name} is foreign or has a substituted implementation, and its result type is generic over types, so it could return a witness"
    let used := info.type.getUsedConstants ++
      ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    for target in used.filter (anyValue env) do
      problems := problems.push s!"{name} uses {target}, which can produce a value of any type"
  unless problems.isEmpty do
    throwError "constructor audit failed:\n{"\n".intercalate problems.toList}"

end LeanPi.Audit

#eval LeanPi.Audit.run
