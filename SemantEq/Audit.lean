import Lean
import SemantEq.Config
import SemantEq.Logic

/-!
# Proof audits

Checks every accepted proof:
* `auditProof`: verifies the antecedent is reached, rejects local `.axiomInfo`,
  checks `collectAxioms ⊆ {propext, Quot.sound, Classical.choice}` on every local
  `.thmInfo`, skips body expansion only for pre-search internal details
  (`preSearchEnv.contains c && (privateToUserName c).isInternalDetail`, so
  `_proof_N` auxiliaries minted during proof search are still audited), and
  grades all non-local constants by category.
* `constructsFalse?`: fixes the negated-goal (`¬Q`) polarity bypass so
  `False.elim`/`absurd` are banned at all polarities and contradictory-hypothesis
  proofs of `¬Q` (deriving `False` without using the negated goal binder) are
  rejected.
* `detectInvolutionDuality`: flags proofs applying the antecedent to non-simple
  arguments (such as `sᶜ` in `s ∩ t = t ∩ s ↔ s ∪ t = t ∪ s`) or dualized type
  arguments (`OrderDual`, `MulOpposite`), while allowing variables, numerals,
  casts/projections, and benign ±1 index shifts.
-/

namespace SemantEq
open Lean Meta

/-- Structural-logic constants for `restrictedFinder`. -/
def structuralWhitelist : NameSet := .ofList [
  ``And.intro, ``And.left, ``And.right, ``And.elim, ``And.symm,
  ``Or.inl, ``Or.inr, ``Or.elim, ``Or.symm, ``Or.resolve_left, ``Or.resolve_right,
  ``Iff.intro, ``Iff.mp, ``Iff.mpr, ``Iff.refl, ``Iff.rfl, ``Iff.symm, ``Iff.trans,
  ``Iff.of_eq,
  ``Exists.intro, ``Exists.elim, ``Exists.imp,
  `Fact.out,
  ``Exists.casesOn, ``Exists.rec, ``Or.casesOn, ``Or.rec,
  ``And.casesOn, ``And.rec, ``Iff.casesOn, ``Iff.rec,
  ``Eq.casesOn, ``Eq.ndrec, ``Eq.rec,
  ``Eq.refl, ``Eq.symm, ``Eq.trans, ``Eq.mp, ``Eq.mpr, ``Eq.subst, ``Eq.substr,
  ``HEq.refl, ``rfl, ``cast, ``eq_of_heq, ``heq_of_eq, ``propext, ``congr,
  ``congrArg, ``congrFun, ``funext,
  ``id, ``True.intro, ``trivial, ``Not.intro,
  ``letFun, ``flip, ``Function.comp,
  ``of_eq_true, ``of_eq_false, ``eq_true, ``eq_false, ``eq_self_iff_true,
  ``implies_congr, ``forall_congr, ``iff_self, ``Trans.trans,
  `le_refl, `zero_le_one, `zero_lt_one, `one_pos, ``Nat.zero_le
]

/-- Core numeric side-condition dischargers. -/
def sideConditionCore : List Name :=
  [`le_refl, `zero_le_one, `zero_lt_one, `one_pos, ``Nat.zero_le]

/-- Monotonicity + membership pack for conditional-cast side goals. -/
def sideConditionExtra : List Name :=
  [`le_of_lt, `two_pos, `two_ne_zero, `Nat.one_le_two_pow, `one_le_two,
   `Nat.pow_le_pow_right, `Nat.pow_le_pow_left, `Nat.one_le_iff_ne_zero,
   `Finset.mem_range, `Finset.mem_Icc, `Finset.mem_Ico]

/-- The side-condition pack: core plus extra. -/
def sideConditionLemmas : List Name := sideConditionCore ++ sideConditionExtra

/-- Transport (in)equalities along local equations. -/
def eqTransportLemmas : List Name :=
  [`lt_of_lt_of_eq, `lt_of_eq_of_lt]

/-- Curated plumbing bridge lemmas for normalization. -/
def plumbingLemmas : Array Name := #[
  -- logic / negation plumbing
  `not_exists, `Classical.not_forall, `not_and, `not_or, `Classical.not_not,
  `not_imp, `imp_forall_iff, `not_false_eq_true, `not_true_eq_false,
  `forall_and, `exists_prop, `exists_and_left, `exists_and_right,
  `and_assoc, `and_comm, `or_assoc, `or_comm, `iff_comm, `eq_comm, `ne_eq,
  `and_imp, `imp_and, `not_lt, `not_le,
  -- decidability / bool plumbing
  `decide_eq_true_iff, `Bool.coe_iff_coe,
  -- numeral-power & coercion bridges
  `pow_two, `sq, `Int.ofNat_sub,
  -- set / membership bridges
  `Set.mem_setOf_eq, `Set.ext_iff, `Set.mem_singleton_iff, `Set.mem_insert_iff,
  `Set.mem_image, `Set.mem_inter_iff, `Set.mem_union, `Set.nonempty_def, `Set.mem_diff,
  `Set.mem_range, `Set.mem_Ioo, `Set.mem_Ico, `Set.mem_Icc, `Set.mem_Ioi,
  `Set.mem_Iio, `Set.mem_Ici, `Set.mem_Iic, `Set.nonempty_iff_ne_empty,
  `Set.not_infinite, `Set.image_univ, `Set.mem_def,
  -- finset bridges
  `Finset.mem_insert, `Finset.mem_singleton,
  `Finset.mem_range, `Finset.mem_Icc, `Finset.mem_Ico, `Finset.mem_Ioc,
  `Finset.coe_mem, `Finset.range_eq_Ico,
  -- structure / injectivity bridges
  `Prod.mk.injEq, `Prod.ext_iff, `Subtype.ext_iff, `Subtype.coe_lt_coe,
  `Subtype.coe_le_coe
]

/-- Permutative commutativity plumbing rules added at low simp priority (`prio := 100`)
so domain-specific Eq/Iff bridges fire before `eq_comm` flips equalities by term ordering. -/
def permutativePlumbing : NameSet := .ofList [
  `eq_comm, `iff_comm, `and_comm, `or_comm
]

/-- Is `n` a theorem-like constant whose conclusion head is Eq/Iff-shaped? -/
def eqIffConclusioned (n : Name) : MetaM Bool := do
  let some info := (← getEnv).find? n | return false
  let plainOk ← forallTelescope info.type fun _ concl =>
    pure (match concl.getAppFn with
      | .const head _ => acceptedHeads.contains head
      | _ => false)
  if plainOk then return true
  forallTelescopeReducing info.type fun _ concl => do
    match concl.getAppFn with
    | .const head _ => return acceptedHeads.contains head
    | _ => return false

/-- Is the matched side of this rewrite lemma a fully concrete data pattern? -/
def concretePattern (lem : Name) (symm : Bool) : MetaM Bool := do
  let some info := (← getEnv).find? lem | return false
  forallTelescope info.type fun _ concl => do
    let args := concl.getAppArgs
    let sides? : Option (Expr × Expr) :=
      match concl.getAppFn.constName?.getD .anonymous, args.size with
      | ``Eq, 3 => some (args[1]!, args[2]!)
      | ``Iff, 2 => some (args[0]!, args[1]!)
      | _, _ => none
    let some (lhs, rhs) := sides? | return false
    let side := if symm then rhs else lhs
    if side.hasFVar then return false
    return !(← isProp side)

/-- Process-global memo of `auditProof`'s module-level constant grading. -/
initialize auditGradeCache : IO.Ref (Lean.NameMap Bool) ← IO.mkRef {}

/-- True iff `c` is a pre-search statement-elaboration internal helper (e.g.
`c._proof_1` minted when elaborating `Fin 5` in the statement, not a `_proof_N`
auxiliary minted during `proveGoal`). -/
def isPreSearchInternalDetail (preSearchEnv : Environment) (c : Name) : Bool :=
  preSearchEnv.contains c && (privateToUserName c).isInternalDetail

/-- Proof audit:
* Checks `ante` is reached and `sorryAx` is never reached outside `ante`.
* For every local constant `c`:
  - `.axiomInfo _`: reject.
  - `.thmInfo _`: runs `collectAxioms c` and rejects if any axiom lies outside
    `{propext, Quot.sound, Classical.choice}`; skips body expansion only when
    `preSearchEnv.contains c && (privateToUserName c).isInternalDetail`.
  - `.defnInfo _`: expands with `allowOpaque := true`.
  - `.inductInfo _ | .ctorInfo _ | .recInfo _`: data (allowed).
  - `.opaqueInfo _` or missing constant: fail closed.
* For module-level constants: categorical grading (non-Prop, eliminator,
  schematic, bridge, or side-condition pack). -/
partial def auditProof (preSearchEnv : Environment) (ante : Name) (proof : Expr)
    : MetaM (Option String) := do
  if (← getConfig).noProofAudit then return none
  let env ← getEnv
  let mut queue := proof.getUsedConstantsAsSet.toList
  let mut visited : NameSet := {}
  let mut anteUsed := false
  while h : !queue.isEmpty do
    let c := queue.head (by simpa using h)
    queue := queue.tail
    if visited.contains c then
      continue
    visited := visited.insert c
    if c == ante then
      anteUsed := true
      continue
    if c == ``sorryAx then
      return some "reaches sorryAx outside the antecedent"
    if isLocalConst env c then
      match env.toKernelEnv.find? c <|> env.find? c with
      | some (.axiomInfo _) =>
        return some s!"uses the unproved local axiom {c}"
      | some (.thmInfo _) =>
        let axs ← Lean.collectAxioms c
        if axs.any (fun a => !isStdAxiom a) then
          return some s!"uses the unproved local theorem {c}"
        unless isPreSearchInternalDetail preSearchEnv c do
          match valueOf? env c (allowOpaque := true) with
          | some v => queue := v.getUsedConstantsAsSet.toList ++ queue
          | none => return some s!"local theorem {c} has no inspectable body (fail-closed)"
      | some (.defnInfo _) =>
        match valueOf? env c (allowOpaque := true) with
        | some v => queue := v.getUsedConstantsAsSet.toList ++ queue
        | none => return some s!"local definition {c} has no inspectable body (fail-closed)"
      | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) =>
        pure ()
      | some (.opaqueInfo _) =>
        return some s!"uses opaque local constant {c} (fail-closed)"
      | some (.quotInfo _) =>
        pure ()
      | none =>
        return some s!"uses unknown/missing local constant {c} (fail-closed)"
      continue
    let ok ← match (← auditGradeCache.get).find? c with
      | some b => pure b
      | none => do
        let b ← do
          if let some info := env.find? c then
            if !(← isProp info.type) then pure true
            else if ← isEliminatorConst env c then pure true
            else if schematicType info.type then pure true
            else if ← bridgeConclusion env info.type then pure true
            else pure (sideConditionLemmas.contains c || eqTransportLemmas.contains c)
          else pure false
        auditGradeCache.modify (·.insert c b)
        pure b
    unless ok do
      return some s!"uses non-Eq/Iff library fact {c}"
  unless anteUsed do
    return some "antecedent unused"
  return none

/-- Strict ex-falso eliminators banned at all polarities (even inside `¬Q`). -/
def strictExFalsoConstants : NameSet := .ofList [
  ``False.elim, ``False.rec, ``False.casesOn, ``absurd
]

/-- Does the proof construct `False` illegitimately?
* `strictExFalsoConstants` (`False.elim`, `False.rec`, `False.casesOn`, `absurd`)
  are banned at every polarity, even inside a negated goal `¬Q`.
* `Not.elim` is banned in positive position (`negFVars.isEmpty`) and allowed only
  inside a genuine negation binder `fun (hq : Q) => ...`.
* Inside a negation binder (`!negFVars.isEmpty`), any `False`-typed subterm that
  does not depend on any FVar in `negFVars` is rejected, catching contradictory-
  hypothesis proofs of `¬Q`.
* Local constants are expanded with `allowOpaque := true` (skipping body expansion
  only for pre-search internal details); local axioms and valueless locals fail closed. -/
partial def constructsFalse? (preSearchEnv : Environment)
    (visited : IO.Ref (NameSet × NameSet))
    (negFVars : FVarIdSet) (e : Expr) : MetaM (Option String) := do
  let reasonPos := "constructs `False`: the goal is closed from a derived \
    contradiction rather than by transporting the antecedent's content"
  let reasonNeg := "constructs `False` independent of the negated goal hypothesis \
    (contradictory hypotheses)"
  let isFalseTy (t : Expr) : MetaM Bool := do
    let ty? ← try pure (some (← inferType t)) catch _ => pure none
    match ty? with
    | some ty =>
      let tyWh ← try whnf ty catch _ => pure ty
      pure (tyWh.isConstOf ``False)
    | none    => pure false
  let checkFalseNode (t : Expr) : MetaM (Option String) := do
    if !(← isFalseTy t) then return none
    if negFVars.isEmpty then
      return some reasonPos
    if !t.hasAnyFVar negFVars.contains then
      return some reasonNeg
    return none
  let checkConst (c : Name) : MetaM (Option String) := do
    if strictExFalsoConstants.contains c then
      return some s!"ex-falso eliminator {c} forbidden (even under negation)"
    if negFVars.isEmpty && exFalsoConstants.contains c then
      return some s!"ex-falso eliminator {c} in positive position"
    let env ← getEnv
    if isLocalConst env c then
      match env.toKernelEnv.find? c <|> env.find? c with
      | some (.axiomInfo _) =>
        return some s!"uses unproved local axiom {c}"
      | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) | some (.quotInfo _) =>
        return none
      | some (.opaqueInfo _) =>
        return some s!"uses opaque local constant {c} (fail-closed)"
      | some _ =>
        let (seenPos, seenNeg) ← visited.get
        let inPos := negFVars.isEmpty
        let seen := if inPos then seenPos.contains c else seenNeg.contains c
        unless seen do
          visited.modify fun (p, n) =>
            if inPos then (p.insert c, n) else (p, n.insert c)
          let skipBody := isPreSearchInternalDetail preSearchEnv c
          unless skipBody do
            if let some v := valueOf? env c (allowOpaque := true) then
              return ← constructsFalse? preSearchEnv visited {} v
            else
              return some s!"valueless local constant {c} in constructsFalse? (fail-closed)"
      | none =>
        return some s!"unknown local constant {c} in constructsFalse? (fail-closed)"
    return none
  match e with
  | .app .. =>
    if let some r ← checkFalseNode e then return some r
    for a in e.getAppArgs do
      if let some r ← constructsFalse? preSearchEnv visited negFVars a then return some r
    match e.getAppFn with
    | .lam .. => constructsFalse? preSearchEnv visited negFVars e.getAppFn
    | .const c _ => checkConst c
    | _ => return none
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => do
      let body := b.instantiate1 x
      let isNegBinder := (← isFalseTy body) && b.hasLooseBVar 0
      let negFVars' := if isNegBinder then negFVars.insert x.fvarId! else negFVars
      constructsFalse? preSearchEnv visited negFVars' body
  | .letE n t v b _ =>
    if let some r ← checkFalseNode e then return some r
    if let some r ← constructsFalse? preSearchEnv visited negFVars v then return some r
    withLetDecl n t v fun x =>
      constructsFalse? preSearchEnv visited negFVars (b.instantiate1 x)
  | .proj _ _ b =>
    if let some r ← checkFalseNode e then return some r
    constructsFalse? preSearchEnv visited negFVars b
  | .fvar _ =>
    checkFalseNode e
  | .const c _ =>
    if let some r ← checkFalseNode e then return some r
    checkConst c
  | .mdata _ b => constructsFalse? preSearchEnv visited negFVars b
  | _ => return none

/-- Reject a close that proves its goal from a constructed `False`. -/
def exFalsoVacuous? (preSearchEnv : Environment) (_ante : Name) (proof : Expr)
    : MetaM (Option String) := do
  if (← getConfig).noP0 then return none
  let visited ← IO.mkRef (({} : NameSet), ({} : NameSet))
  let r ← constructsFalse? preSearchEnv visited {} proof
  if r.isSome then
    if (← getConfig).trace then
      IO.eprintln s!"[exfalso-trace] rejected proof term:\n{← Meta.ppExpr proof}"
  return r

/-! ## Involution-duality detector

Flags proofs that apply the antecedent theorem to non-simple value arguments
(such as `tᶜ` / `sᶜ` in `s ∩ t = t ∩ s ↔ s ∪ t = t ∪ s`) or dualized type
arguments (`OrderDual`, `MulOpposite`), while permitting variables, numerals,
casts/coercions/projections, and benign ±1 index shifts (`n + 1`, `Fin.succ`).
-/

private def simpleCastHeads : NameSet := .ofList [
  ``OfNat.ofNat, ``Nat.zero, ``Nat.succ, ``Int.ofNat, ``id, ``cast,
  ``Eq.mp, ``Eq.mpr, ``Eq.ndrec, ``Eq.rec,
  ``Subtype.val, ``Subtype.mk, ``Fin.val, ``Fin.mk,
  ``Prod.mk, ``Prod.fst, ``Prod.snd, ``Sigma.mk, ``Sigma.fst, ``Sigma.snd,
  ``NatCast.natCast, ``IntCast.intCast, ``Coe.coe, ``CoeTC.coe,
  ``CoeHead.coe, ``CoeTail.coe, ``CoeHTCT.coe, ``CoeFun.coe,
  `RatCast.ratCast, `Nat.cast, `Int.cast, `Rat.cast, `DFunLike.coe,
  `Fin.cast, `Fin.succ, `Fin.castSucc, `Fin.pred, `Fin.rev,
  `ENNReal.ofReal, `ENNReal.toReal, `NNReal.toReal, `Real.toNNReal,
  `Equiv.toFun, `Finset.toSet, `List.toFinset, `Set.Elem
]

private def dualTypeHeads : NameSet := .ofList [
  `OrderDual, `MulOpposite, `AddOpposite, `OrderDual.toDual, `OrderDual.ofDual,
  `MulOpposite.op, `MulOpposite.unop, `AddOpposite.op, `AddOpposite.unop
]

private def isNumeralOne (e : Expr) : Bool :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal 1) => true
  | _ =>
    match e.getAppFn with
    | .const c _ =>
      if c == ``OfNat.ofNat then
        let args := e.getAppArgs
        args.size ≥ 2 && (match args[1]! with | .lit (.natVal 1) => true | _ => false)
      else if c == ``Nat.succ then
        let args := e.getAppArgs
        args.size == 1 && args[0]!.isConstOf ``Nat.zero
      else false
    | _ => false

private partial def isSimpleValueArg (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  match e with
  | .fvar _ | .bvar _ | .lit _ | .const _ _ | .sort _ => return true
  | .proj _ _ b => isSimpleValueArg b
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => isSimpleValueArg (b.instantiate1 x)
  | .letE n t v b _ =>
    if !(← isSimpleValueArg v) then return false
    withLetDecl n t v fun x => isSimpleValueArg (b.instantiate1 x)
  | .app .. =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if fn.isFVar || fn.isBVar then
      for a in args do
        let aTy? ← inferTypeSafe a
        let skip ← match aTy? with
          | some ty => pure ((← isPropSafe ty) || (← isClassSafe ty).isSome || ty.isSort)
          | none => pure false
        unless skip do
          if !(← isSimpleValueArg a) then return false
      return true
    let .const h _ := fn | return false
    if simpleCastHeads.contains h then
      for a in args do
        let aTy? ← inferTypeSafe a
        let skip ← match aTy? with
          | some ty => pure ((← isPropSafe ty) || (← isClassSafe ty).isSome || ty.isSort)
          | none => pure false
        unless skip do
          if !(← isSimpleValueArg a) then return false
      return true
    -- Allow benign ±1 index shifts (`x + 1`, `1 + x`, `x - 1`)
    if h == ``HAdd.hAdd || h == ``Add.add || h == ``HSub.hSub || h == ``Sub.sub then
      if args.size ≥ 2 then
        let lhs := args[args.size - 2]!
        let rhs := args[args.size - 1]!
        if isNumeralOne rhs && (← isSimpleValueArg lhs) then return true
        if (h == ``HAdd.hAdd || h == ``Add.add) && isNumeralOne lhs && (← isSimpleValueArg rhs) then
          return true
    return false
  | _ => return false

private def mentionsDualType (e : Expr) : Bool :=
  e.getUsedConstants.any dualTypeHeads.contains

/-- Walk `proof` and detect any application of `ante` to non-simple value
arguments (such as `tᶜ`, `sᶜ`, `-x`, `x⁻¹`) or dualized type arguments.
Returns diagnostic descriptions of every flagged application (empty if clean). -/
partial def detectInvolutionDuality (preSearchEnv : Environment) (ante : Name)
    (proof : Expr) : MetaM (Array String) := do
  let flagsRef ← IO.mkRef (#[] : Array String)
  let visitedRef ← IO.mkRef ({} : NameSet)
  let env ← getEnv
  let anteTy? := (env.find? ante).map (·.type)
  let rec walk (e : Expr) : MetaM Unit := do
    match e with
    | .mdata _ b => walk b
    | .lam n t b bi =>
      withLocalDecl n bi t fun x => walk (b.instantiate1 x)
    | .letE n t v b _ =>
      walk v
      withLetDecl n t v fun x => walk (b.instantiate1 x)
    | .proj _ _ b => walk b
    | .const c _ =>
      if isLocalConst env c && c != ante && !isPreSearchInternalDetail preSearchEnv c then
        unless (← visitedRef.get).contains c do
          visitedRef.modify (·.insert c)
          if let some v := valueOf? env c (allowOpaque := true) then
            walk v
    | .app .. =>
      let fn := e.getAppFn.consumeMData
      let args := e.getAppArgs
      if fn.isConstOf ante then
        if let some anteTy := anteTy? then
          try
            forallBoundedTelescope anteTy args.size fun params _ => do
              for i in [0:min params.size args.size] do
                let pDecl ← params[i]!.fvarId!.getDecl
                let arg := args[i]!
                if pDecl.binderInfo == .instImplicit then continue
                if ← isPropSafe pDecl.type then continue
                let pTyWh ← try whnf pDecl.type catch _ => pure pDecl.type
                if pTyWh.isSort then
                  if mentionsDualType arg then
                    let pp ← try pure (toString (← Meta.ppExpr arg)) catch _ => pure "<expr>"
                    flagsRef.modify (·.push s!"ante applied to dualized type arg `{takeChars pp 80}`")
                  continue
                if !(← isSimpleValueArg arg) then
                  let pp ← try pure (toString (← Meta.ppExpr arg)) catch _ => pure "<expr>"
                  let headName := arg.consumeMData.getAppFn.constName?.map (·.toString) |>.getD "<expr>"
                  flagsRef.modify (·.push s!"ante applied to non-simple arg `{takeChars pp 80}` (head: {headName})")
          catch _ => pure ()
      for a in args do walk a
      match fn with
      | .lam .. => walk fn
      | .const c _ =>
        if c != ante then walk fn
      | _ => pure ()
    | _ => pure ()
  walk proof
  let raw ← flagsRef.get
  let mut out : Array String := #[]
  for f in raw do
    unless out.contains f do out := out.push f
  return out

end SemantEq
