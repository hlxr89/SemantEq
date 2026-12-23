import Lean

/-!
# Shared logical vocabulary and grading helpers

Both programs judge library constants by the same categories: the evaluator's
proof audit (`auditProof`) and the checker's constant grading (`categorize`,
`bridgeGradeType`) are built from the definitions here, so a constant is
schematic, an eliminator or bridge-grade by exactly one piece of code. The
heartbeat scoping and the exception-safe wrappers used throughout live here as
well.
-/

namespace SemantEq

open Lean Meta

/-- Conclusion heads accepted for non-structural library lemmas: rewrite-grade
facts only. -/
def acceptedHeads : List Name := [``Eq, ``Iff, ``HEq, ``Ne]

/-- Ex-falso eliminators: constants whose whole job is `False → C`. They need
an explicit ban: their types are universe-polymorphic (`… → C : Sort u`), so
the exemption of non-Prop constants would grade them as data, and they leave
no `False`-typed subterm behind (`@absurd a b h hn : b` reduces to `False`
only under δ), so the `False`-typed-node scan cannot see them. -/
def exFalsoConstants : NameSet := .ofList [
  ``False.elim, ``False.rec, ``False.casesOn, ``absurd, ``Not.elim
]

/-- Eliminators of the other empty types: they prove anything without a `False`
node (the checker bans them together with `exFalsoConstants`). -/
def emptyTypeEliminators : List Name :=
  [``Fin.elim0, ``Empty.elim, ``Empty.rec, ``PEmpty.elim, ``PEmpty.rec,
   `IsEmpty.elim, `IsEmpty.elim', `IsEmpty.false]

/-- Core logical vocabulary for the schematic test. A constant whose type is
built solely from sorts, variables and these heads is a tautology schema and
cannot carry domain content. -/
def coreLogic : NameSet := .ofList
  [``Eq, ``HEq, ``Iff, ``And, ``Or, ``Not, ``Ne, ``Exists, ``True, ``False]

/-- Namespace closure: `Exists.intro`, `Or.inl`, `And.casesOn` belong to core
logic by their root, so constructor and eliminator mentions inside a
core-logic type do not break schematicity. -/
def coreLogicName (c : Name) : Bool :=
  coreLogic.contains c || coreLogic.contains c.getRoot

/-- Is this type a pure logical schema? Allowed: sorts, bound and free
variables, Pi and lambda, and applications headed by a variable or a
core-logic constant. -/
partial def schematicType : Expr → Bool
  | .sort _ => true
  | .bvar _ => true
  | .fvar _ => true
  | .mdata _ b => schematicType b
  | .forallE _ d b _ => schematicType d && schematicType b
  | .lam _ d b _ => schematicType d && schematicType b
  | .const c _ => coreLogicName c
  | e@(.app ..) =>
    let f := e.getAppFn
    let headOk := match f with
      | .bvar _ => true
      | .fvar _ => true
      | .const c _ => coreLogicName c
      | _ => false
    headOk && e.getAppArgs.all schematicType
  | _ => false

/-- Case-split-style name suffixes (heuristic half of the eliminator test). -/
def elimSuffix (c : Name) : Bool :=
  match c with
  | .str _ s => s == "casesOn" || s == "rec" || s == "recOn"
      || s == "elim" || s == "byCases"
  | _ => false

/-- A genuine eliminator: a real recursor, or an elim-suffix-named constant
whose plain conclusion is variable-headed (a motive). A bridge lemma that
merely happens to be named `*.elim` (Eq/Iff-headed conclusion) is excluded. -/
def isEliminatorConst (env : Environment) (c : Name) : MetaM Bool := do
  match env.find? c with
  | some (.recInfo _) => return true
  | some info =>
    if !elimSuffix c then return false
    try
      forallTelescope info.type fun _ concl =>
        pure concl.getAppFn.isFVar
    catch _ => return false
  | none => return false

/-- An environment-local constant (declared by the input, not imported). -/
def isLocalConst (env : Environment) (c : Name) : Bool :=
  (env.getModuleIdxFor? c).isNone

/-- Standard Lean axioms permitted in statements and proofs. -/
def isStdAxiom (a : Name) : Bool :=
  a == ``propext || a == ``Quot.sound || a == ``Classical.choice

/-- Does constant `c` live under side namespace `ns`, accounting for Lean 4
private-name mangling (`_private.<mod>.<ns>.<name>`)? -/
def inSideNs (ns : Name) (c : Name) : Bool :=
  ns.isPrefixOf c || ns.isPrefixOf (privateToUserName c)

/-- Strip side namespace `ns` (and any `_private` prefix) from `c`. -/
def stripSideNs (ns : Name) (c : Name) : Name :=
  (privateToUserName c).replacePrefix ns .anonymous

/-- Strict elaboration options locked across isolated and merged elaboration:
`relaxedAutoImplicit = false` (matching `lakefile.toml`) and
`Elab.async = false` so kernel declarations and axioms are immediately
inspectable. -/
def strictOptions (opts : Options := {}) : Options :=
  (opts.setBool `relaxedAutoImplicit false).setBool `Elab.async false

/-- Constant value with a kernel-environment fallback: private auxiliaries
have `value? = none` in the elaboration environment (`#print axioms` resolves
through the kernel environment the same way). `allowOpaque` also looks
through opaque constants (the checker's reading of in-file theorems). -/
def valueOf? (env : Environment) (c : Name) (allowOpaque := false) : Option Expr := do
  let info ← env.toKernelEnv.find? c <|> env.find? c
  info.value? (allowOpaque := allowOpaque)

/-- Is the conclusion of this statement type bridge-grade? -/
def bridgeConclusion (env : Environment) (ty : Expr) : MetaM Bool := do
  let plain ← try
    forallTelescope ty fun _ concl =>
      pure (match concl.getAppFn with
        | .const h _ => acceptedHeads.contains h
        | .fvar _ => true
        | _ => false)
    catch _ => pure false
  if plain then return true
  try
    forallTelescopeReducing ty fun _ concl => do
      match concl.getAppFn with
      | .const h _ =>
        if acceptedHeads.contains h || isClass env h then return true
        return (← Meta.isClass? concl).isSome
      | .fvar _ => return true
      | _ => return false
  catch _ => return false

/-! ## Exception-safe wrappers -/

/-- `isProp` that answers `false` on an exception. -/
def isPropSafe (e : Expr) : MetaM Bool := do
  try Meta.isProp e catch _ => return false

/-- `isProof` that answers `false` on an exception. -/
def isProofSafe (e : Expr) : MetaM Bool := do
  try Meta.isProof e catch _ => return false

/-- `isDefEq` that answers `false` on an exception. -/
def isDefEqSafe (a b : Expr) : MetaM Bool := do
  try Meta.isDefEq a b catch _ => return false

/-- `isClass?` that answers `none` on an exception. -/
def isClassSafe (ty : Expr) : MetaM (Option Name) := do
  try Meta.isClass? ty catch _ => return none

/-- `inferType` that also survives runtime exceptions (heartbeats, recursion
depth), which a plain `try … catch` in MetaM does not intercept. -/
def inferTypeSafe (e : Expr) : MetaM (Option Expr) := do
  tryCatchRuntimeEx (do return some (← inferType e)) (fun _ => return none)

/-- A definitional-equality test with a small heartbeat budget of its own, for
the guards that only need a cheap answer; a timeout counts as "not equal". -/
def isDefEqCheap (a b : Expr) : MetaM Bool := do
  withoutModifyingState do
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000000 }) do
      Core.withCurrHeartbeats do
        tryCatchRuntimeEx (isDefEq a b) (fun _ => pure false)

/-! ## Heartbeat scoping -/

/-- Run `x` under a heartbeat budget of `n` option units (1 unit = 1000 raw
heartbeats). -/
def withHeartbeats {m : Type → Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadReaderOf Core.Context m] [MonadWithReaderOf Core.Context m]
    (n : Nat) (capToRemaining : Bool) (x : m α) : m α := do
  let now ← IO.getNumHeartbeats
  let budget ← if capToRemaining then do
      let ctx ← readThe Core.Context
      let remaining :=
        if ctx.maxHeartbeats == 0 then n * 1000
        else ctx.maxHeartbeats - (now - ctx.initHeartbeats)
      pure (max 1 (min (n * 1000) remaining))
    else pure (n * 1000)
  withTheReader Core.Context
    (fun c => { c with initHeartbeats := now, maxHeartbeats := budget }) x

/-- Three-way outcome for guarded decision procedures so runtime exceptions or
heartbeat exhaustion are never conflated with `false`. -/
inductive TriBool where
  | proved
  | notProved
  | unknown (err : String := "")
  deriving BEq, Inhabited

/-- Run a boolean check, preserving runtime exceptions/timeouts as `.unknown`. -/
def runTriBool {m : Type → Type} [Monad m] [MonadRuntimeException m] [MonadLiftT BaseIO m]
    (x : m Bool) : m TriBool :=
  tryCatchRuntimeEx
    (do return if (← x) then .proved else .notProved)
    (fun e => do return .unknown (← (e.toMessageData.toString : BaseIO String)))

/-- Fail-closed helper for vacuity replays: runtime exceptions or heartbeat kills
return `true` (treated as vacuous/rejected rather than silently accepted). -/
def orTrue {m : Type → Type} [Monad m] [MonadRuntimeException m] (x : m Bool) : m Bool :=
  tryCatchRuntimeEx x (fun _ => pure true)

/-- Runtime exceptions (deterministic timeouts, recursion depth) become `false`. -/
def orFalse {m : Type → Type} [Monad m] [MonadRuntimeException m] (x : m Bool) : m Bool :=
  tryCatchRuntimeEx x (fun _ => pure false)

/-- Absolute heartbeat budget of one discovery probe, in option units (1 unit
= 1000 raw heartbeats). -/
def probeBudget : Nat := 50000

/-! ## Strings -/

/-- Codepoint-safe truncation: `String.take` works on byte offsets and panics
on a mid-UTF-8 boundary. -/
def takeChars (s : String) (n : Nat) : String :=
  if s.length ≤ n then s else String.ofList (s.toList.take n)

end SemantEq
