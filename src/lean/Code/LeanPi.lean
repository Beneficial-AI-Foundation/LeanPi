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
import LeanPi.Lifecycle
import LeanPi.Lock
import Proofs.Code.LockTheorems
import Proofs.Code.LockTraces
import Proofs.Code.LifecycleTheorems
import Proofs.Code.LifecycleTraces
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
import LeanPi.Transcript
import Proofs.Code.TranscriptTheorems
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
import Proofs.Code.Verified
import Specs.SecondarySpecs.Runtime.Lifecycle
import Specs.SecondarySpecs.Runtime.Lock
import Specs.SecondarySpecs.Runtime.Transcript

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
4. No scanned postulate or opaque declaration may mention a witness type in its type,
   directly or through scanned definitions such as `abbrev` aliases. For a foreign
   declaration the walk also enters the fields of scanned inductive types, since
   foreign code can fill them with anything.
5. The foreign declarations must be opaque. Their signatures and the constructor types
   of reachable scanned inductives are pinned after unfolding scanned definitions.
   Foreign code can return any value, and a type that
   never mentions a witness can still deliver one: through a type parameter, as
   `IO α` in `opaque f {α : Type} : IO α`, a type-valued field, or a writable
   reference. So a person reviews each new or changed signature when pinning it.
6. No scanned declaration may substitute an implementation or register an initializer.
   Compiled code must agree with the body the audit inspected.
7. No scanned constant may be marked `isUnsafe`. Such code can produce a value of
   any type, for example with `unsafeCast`.
8. No scanned constant may use a postulate other than `propext`, `Classical.choice`
   and `Quot.sound` in its type or value. `sorryAx`, which a missing proof elaborates
   to, can produce a value of any type, a witness included, without the constructor.
9. `Main` must be loaded, so that removing `import Main` cannot hide it.

A kernel state, such as `Lifecycle.LifecycleState`, is a witness listed with its kernel module
and the module of its theorems. Constants of the kernel module, and theorems and matchers of
the theorem module, may refer to the constructor without being pinned. Everything else follows
the rules above, so code outside the kernel can only call its minters (the initial state and the
step function); the generated wrappers stay constructor-like.

A Lean upgrade can rename generated constants. The build then fails and prints the
observed set; review it and re-pin.
-/

open Lean Meta

namespace LeanPi.Audit

/-- A witness type, the constants allowed to mint it, and the generated constants that
also refer to its constructor. Names are compared as printed by `Name.toString`. For a kernel
state, `kernel` is the module whose constants may all refer to it, and `proofs` the module
whose theorems and matchers may. -/
structure Witness where
  type : Name
  minters : List String
  generated : List String
  kernel : Option Name := none
  proofs : Option Name := none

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
      "_private.LeanPi.Auth.0.LeanPi.Auth.CheckedSplice.mk.sizeOf_spec"] },
  { type := ``LeanPi.Lifecycle.LifecycleState
    minters := ["LeanPi.Lifecycle.LifecycleState.init", "LeanPi.Lifecycle.lifecycleStep"]
    generated := []
    kernel := `LeanPi.Lifecycle
    proofs := `Proofs.Code.LifecycleTheorems },
  { type := ``LeanPi.Lock.LockClient
    minters := ["LeanPi.Lock.LockClient.init", "LeanPi.Lock.lockStep"]
    generated := []
    kernel := `LeanPi.Lock
    proofs := `Proofs.Code.LockTheorems }
]

/-- Every foreign declaration and its reachable constructors. Review a new or changed
signature before pinning it: it must not be able to return a witness. -/
def foreign : List String := [
  "LeanPi.Curl.abort : LeanPi.Curl.Handle.type → IO Unit",
  "LeanPi.Curl.close : LeanPi.Curl.Handle.type → IO Unit",
  "LeanPi.Curl.headers : LeanPi.Curl.Handle.type → IO ByteArray",
  "LeanPi.Curl.status : LeanPi.Curl.Handle.type → IO Nat",
  "LeanPi.FileIO.appendSession : String → LeanPi.FileIO.Identity.type → ByteArray → ByteArray → Option Nat → IO Unit",
  "LeanPi.FileIO.createSession : String → ByteArray → IO LeanPi.FileIO.Identity.type",
  "LeanPi.FileIO.readRegular : String → IO (LeanPi.FileIO.Identity.type × ByteArray)",
  "LeanPi.FileIO.writeInPlace : String → ByteArray → Option (LeanPi.FileIO.Identity.type × ByteArray) → IO Unit",
  "LeanPi.curlVersion : Unit → IO String",
  "_private.LeanPi.Curl.0.LeanPi.Curl.nextRaw : LeanPi.Curl.Handle.type → UInt32 → IO (Option ByteArray)",
  "_private.LeanPi.Curl.0.LeanPi.Curl.openRaw : String → String → Array String → ByteArray → IO LeanPi.Curl.Handle.type",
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

/-- Whether `name` is defined in `module`. -/
private def definedIn (env : Environment) (module : Option Name) (name : Name) : Bool :=
  match env.getModuleIdxFor? name, module with
  | some idx, some module => env.header.moduleNames[idx.toNat]! == module
  | _, _ => false

/-- Whether `name` belongs to the kernel of witness `w`: any constant of its kernel module, or a
theorem or matcher of its theorem module. -/
private def inKernel (env : Environment) (w : Witness) (name : Name) (info : ConstantInfo) : Bool :=
  definedIn env w.kernel name ||
    (definedIn env w.proofs name && (info matches .thmInfo _ || Meta.isMatcherCore env name))

private def returns (info : ConstantInfo) (type : Name) : Bool :=
  info.type.getForallBody.getAppFn.constName? == some type

/-- The postulates that verified code may use: Lean's three standard ones. -/
private def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `name` is a postulate other than the standard ones, such as `sorryAx`. -/
private def otherPostulate (env : Environment) (name : Name) : Bool :=
  match env.find? name with
  | some (.axiomInfo _) => !standardAxioms.contains name
  | _ => false

/-- Print the declaration and each reachable project constructor, unfolding aliases in both. -/
private def foreignPin (env : Environment) (info : ConstantInfo) : MetaM String := do
  let mut todo := [info]
  let mut seen : NameSet := {}
  let mut signatures := #[]
  for _ in [0:100000] do
    let decl :: rest := todo | return " | ".intercalate signatures.toList
    todo := rest
    let type ← deltaExpand decl.type (inScope env)
    let words := ((toString (← ppExpr type)).replace "\n" " ").splitOn " "
    signatures := signatures.push s!"{decl.name} : {" ".intercalate (words.filter (!·.isEmpty))}"
    for name in type.getUsedConstants do
      if inScope env name && !seen.contains name then
        if let some (.inductInfo ind) := env.find? name then
          seen := seen.insert name
          todo := (← ind.ctors.mapM getConstInfo) ++ todo
  throwError "too many reachable constructors while pinning {info.name}"

private def toolchainNote :=
  "This audit targets Lean 4.35. A toolchain upgrade may require reviewing generated ctorIdx implementations."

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
    let inside := scanned.filterMap fun (name, info) =>
      if inKernel env w name info then some name.toString else none
    let observed := sorted <| scanned.filterMap fun (name, info) =>
      if refersTo info ctorLike && !inside.contains name.toString then some name.toString else none
    let expected := sorted ((minters ++ w.generated).filter (!inside.contains ·))
    if observed != expected then
      let extra := observed.filter (!expected.contains ·)
      let missing := expected.filter (!observed.contains ·)
      problems := problems.push
        s!"{w.type}: constructor referrers differ from the pinned list\n  unexpected: {extra}\n  missing: {missing}\n  observed: {observed}"
    for (name, info) in scanned do
      if (info matches .axiomInfo _ | .opaqueInfo _) &&
          mentions env w.type info.type (fields := isExtern env name) then
        problems := problems.push s!"{w.type}: {name} is a postulate or opaque declaration whose type mentions the witness"
  let mut foreignSeen := #[]
  for (name, info) in scanned do
    if isExtern env name then
      unless info matches .opaqueInfo _ do
        problems := problems.push s!"foreign declaration {name} must be opaque"
      foreignSeen := foreignSeen.push (← (foreignPin env info).run')
    if let some impl := Compiler.getImplementedBy? env name then
      problems := problems.push s!"{name} substitutes {impl} as its compiled implementation. {toolchainNote}"
    for attr in [regularInitAttr, builtinInitAttr] do
      if (attr.getParam? env name).isSome then
        problems := problems.push s!"{name} has forbidden initializer attribute [{attr.attr.name}]"
    if info.isUnsafe then
      problems := problems.push s!"{name} is marked isUnsafe, and such code can produce a value of any type. {toolchainNote}"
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
