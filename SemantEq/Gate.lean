import Lean
import SemantEq.Config
import SemantEq.Logic
import SemantEq.Structural
import SemantEq.Arms

/-!
# The essential-use gate

The relevance audit: every part of the goal must need the antecedent. The goal
is decomposed into obligations (conjuncts, biconditional sides, ∃-bodies,
hypothesis decorations), each obligation is first rescued against what the
antecedent itself states, and the rest are probed for antecedent-free
provability with the ladder's own machinery minus the antecedent.

Returns a three-way `GateResult`: `.pass`, `.reject`, or `.incomplete` (when
the safety cap on pending obligations is exceeded or a probe hits an exception
or heartbeat limit), so the gate never silently passes on incomplete audits.
-/

namespace SemantEq
open Lean Meta Elab

/-- One obligation of the relevance audit. -/
structure GateObl where
  expr : Expr
  decoration : Bool
  deriving Inhabited

/-- Recursive obligation decomposer. -/
partial def decomposeObls (xs : Array Expr) (e : Expr) (fuel : Nat)
    (directional : Bool := false) : MetaM (Array GateObl × Bool) := do
  let e ← instantiateMVars e
  let closed (t : Expr) (deco : Bool) : MetaM GateObl := do
    return { expr := ← mkForallFVars xs t, decoration := deco }
  let atom : MetaM (Array GateObl × Bool) := do return (#[← closed e false], false)
  if fuel == 0 then atom
  else match e.getAppFn.constName?.getD .anonymous, e.getAppArgs with
  | ``And, #[a, b] =>
    let (pa, sa) ← decomposeObls xs a (fuel - 1) directional
    let (pb, sb) ← decomposeObls xs b (fuel - 1) directional
    let mut out := pa ++ pb
    if sa then out := out.push (← closed a false)
    if sb then out := out.push (← closed b false)
    return (out, true)
  | ``Iff, #[a, b] =>
    let (pa, sa) ← decomposeObls xs a (fuel - 1) directional
    let (pb, sb) ← decomposeObls xs b (fuel - 1) directional
    let mut out := pa ++ pb
    if sa then out := out.push (← closed a false)
    if sb then out := out.push (← closed b false)
    if directional then
      for arr in [← mkArrow a b, ← mkArrow b a] do
        out := out.push (← closed arr false)
        let (ps, _) ← decomposeObls xs arr (fuel - 1) directional
        out := out ++ ps
    return (out, true)
  | ``Exists, #[_, lam] =>
    if lam.isLambda then
      withLocalDecl lam.bindingName! lam.binderInfo lam.bindingDomain! fun x => do
        let (parts, split) ← decomposeObls (xs.push x) (lam.bindingBody!.instantiate1 x)
          (fuel - 1) directional
        if split then return (parts, true) else atom
    else atom
  | _, _ =>
    if e.isForall then
      let d := e.bindingDomain!
      let dProp ← isPropSafe d
      withLocalDecl e.bindingName! e.binderInfo d fun x => do
        let (parts, split) ← decomposeObls (xs.push x) (e.bindingBody!.instantiate1 x)
          (fuel - 1) directional
        if dProp then
          let dec ← closed d true
          return (parts.push dec, split)
        else
          return (parts, split)
    else atom

/-- Open an obligation's leading non-Prop binders as fresh metavariables. -/
partial def openNonPropBinders (e : Expr) : MetaM Expr := do
  if e.isForall then
    let d := e.bindingDomain!
    let dProp ← isPropSafe d
    if dProp then return e
    let m ← mkFreshExprMVar d
    openNonPropBinders (e.bindingBody!.instantiate1 m)
  else return e

/-- Counterpart rescue: does the closed obligation unify with any closed
antecedent pattern? -/
def matchesAntePattern (obl : Expr) (pats : Array Expr) : MetaM Bool := do
  for p in pats do
    let hit ← withoutModifyingState do
      orFalse <| withHeartbeats 2000 true do
        try
          let b ← openNonPropBinders obl
          let q ← openNonPropBinders p
          if b.getAppFn.isMVar || q.getAppFn.isMVar then pure false
          else isDefEq b q
        catch _ => pure false
    if hit then return true
  return false

/-- Antecedent-free provability, core arms: definitional (`goalDefeqTrue` at
default transparency), structural close (at reducible transparency so
`solveByElim` never exponentially unfolds `closure`/`sInter`/`Set.Subset`),
and restricted normalization. -/
def antefreeProvableCore (obl : Expr) : MetaM Bool := do
  if ← goalDefeqTrue obl then return true
  let s ← saveState
  let ok ← try
    let root ← mkFreshExprMVar obl
    let (_, g) ← root.mvarId!.intros
    withTransparency .reducible do
      if (← structuralCore noAnteLemmas g).isEmpty then
        let proof ← instantiateMVars root
        pure (!proof.hasSorry && !proof.hasExprMVar)
      else pure false
  catch _ => pure false
  restoreState s
  if ok then return true
  let s ← saveState
  let ok ← try
    let root ← mkFreshExprMVar obl
    let (_, g) ← root.mvarId!.intros
    let ctx ← normalizationContext none
    let hyps ← g.getNondepPropHyps
    let (res, _) ← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := hyps)
    let closed ← match res with
      | none => pure true
      | some (_, g') =>
        withTransparency .reducible do
          pure (← structuralCore noAnteLemmas g').isEmpty
    if closed then
      let proof ← instantiateMVars root
      pure (!proof.hasSorry && !proof.hasExprMVar)
    else pure false
  catch _ => pure false
  restoreState s
  return ok

/-- Gate-side term normalization. -/
def gateNormalize (t : Expr) : MetaM Expr := do
  try
    let ctx ← normalizationContext none
    let (r, _) ← Meta.simp t ctx
    pure r.expr
  catch _ => pure t

/-- All obligations of a goal (raw and normalized, deduplicated).
Depth 64 handles long right-associated conjunction chains. -/
def gateObligations (goalType : Expr) : MetaM (Array GateObl) := do
  let collect (t : Expr) : MetaM (Array GateObl) := do
    let (obls, split) ← decomposeObls #[] t 64
    return if split then obls else obls.filter (·.decoration)
  let mut out ← collect goalType
  for o in ← collect (← gateNormalize goalType) do
    unless out.any (·.expr == o.expr) do out := out.push o
  return out

/-- Antecedent rescue pools split into asserted conclusions and assumed hypotheses. -/
structure AntePatterns where
  concl : Array Expr := #[]
  hyps : Array Expr := #[]

/-- The rescue patterns of the antecedent. -/
def anteGatePatterns (ante : Name) (anteCanon? : Option Expr := none)
    : MetaM AntePatterns := do
  let some info := (← getEnv).find? ante | return {}
  let add (arr : Array Expr) (e : Expr) : Array Expr :=
    if arr.contains e then arr else arr.push e
  let mut concl : Array Expr := #[]
  let mut hyps : Array Expr := #[]
  let baseForms := match anteCanon? with
    | some c => [info.type, c]
    | none   => [info.type]
  let mut forms : List Expr := []
  for b in baseForms do
    forms := forms ++ [b, ← gateNormalize b]
  for t in forms do
    concl := add concl t
    let (obls, _) ← decomposeObls #[] t 64 (directional := true)
    for o in obls do
      if o.decoration then hyps := add hyps o.expr
      else concl := add concl o.expr
  return { concl, hyps }

/-- Discovery arm of the antecedent-free prober. -/
def antefreeByRewrite (forbid : NameSet) (obl : Expr)
    (moduleRef? : Option (Meta.LazyDiscrTree.ModuleDiscrTreeRef
                            (Name × Meta.Rewrites.RwDirection)) := none)
    : Term.TermElabM Bool := do
  try
    let moduleRef ← match moduleRef? with
      | some r => pure r
      | none   => Meta.Rewrites.createModuleTreeRef
    Meta.forallTelescope obl fun _ body => do
      let goal ← Meta.mkFreshExprMVar body
      let results ← withHeartbeats probeBudget false <| do
        Meta.Rewrites.findRewrites #[] moduleRef goal.mvarId! body
          (forbidden := forbid) (side := .none)
          (stopAtRfl := false) (max := (← getConfig).discoveryBudget) (leavePercentHeartbeats := 10)
      for r in results do
        if r.rfl? then return true
        let some lem := r.expr.getAppFn.constName? | continue
        if forbid.contains lem then continue
        let ok ← orFalse <| withHeartbeats 3000 false <| withoutModifyingState <| try
            let root ← Meta.mkFreshExprMVar obl
            let (_, g) ← root.mvarId!.intros
            let tgt ← g.getType
            let rr ← g.rewrite tgt (← Meta.mkConstWithFreshMVarLevels lem) r.symm
            let g' ← g.replaceTargetEq rr.eNew rr.eqProof
            let sideRem ← structuralSolve noAnteLemmas rr.mvarIds
            if !sideRem.isEmpty then pure false
            else do
              let byRfl ← try
                  g'.refl
                  pure true
                catch _ => pure false
              let closed ← if byRfl then pure true
                else pure (← structuralCore noAnteLemmas g').isEmpty
              if closed then
                let proof ← instantiateMVars root
                pure (!proof.hasSorry && !proof.hasExprMVar)
              else pure false
          catch _ => pure false
        if ok then return true
      return false
  catch _ => return false

/-- Three-way outcome of the relevance audit: never silently passes on
obligation-cap hit, exception, or heartbeat exhaustion. -/
inductive GateResult where
  | pass
  | reject (reason : String)
  | incomplete (reason : String)
  deriving BEq, Inhabited

/-- Fail-closed relevance audit. -/
def essentialUseAuditCore (ante : Name) (forbid : NameSet) (anteCanon : Expr)
    (goalType : Expr) (_proof : Expr)
    : Term.TermElabM GateResult := do
  if (← getConfig).noEssential then return .pass
  let trace := (← getConfig).trace
  let maxObls := (← getConfig).maxGateObligations
  try
    let auditTree ← Meta.Rewrites.createModuleTreeRef
    let pats ← anteGatePatterns ante (some anteCanon)
    let obls ← gateObligations goalType
    if obls.isEmpty then return .pass
    let mut pending : Array GateObl := #[]
    let mut seen : Array Expr := #[]
    for obl in obls do
      if seen.contains obl.expr then continue
      seen := seen.push obl.expr
      let pool := if obl.decoration then pats.hyps ++ pats.concl else pats.concl
      unless ← matchesAntePattern obl.expr pool do
        pending := pending.push obl
    if pending.size > maxObls then
      let msg := s!"essential-use audit incomplete: {pending.size} pending obligations exceed cap {maxObls}"
      if trace then IO.eprintln s!"[semanteq]   {msg}"
      return .incomplete msg
    for obl in pending do
      let probeRes ← runTriBool do
        let coreHit ← withHeartbeats 100000 false (antefreeProvableCore obl.expr)
        if coreHit then pure true
        else antefreeByRewrite forbid obl.expr (some auditTree)
      match probeRes with
      | .proved =>
        let kind := if obl.decoration then "hypothesis" else "conjunct"
        let pp := toString (← Meta.ppExpr obl.expr)
        return .reject s!"essential-use gate: {kind} `{takeChars pp 90}` is \
          provable without the antecedent (no relational evidence)"
      | .unknown err =>
        let msg := s!"essential-use audit probe incomplete (heartbeat/error): {takeChars err 120}"
        if trace then IO.eprintln s!"[semanteq]   {msg}"
        return .incomplete msg
      | .notProved => pure ()
    return .pass
  catch e =>
    let msg := s!"essential-use audit error (fail-closed): {← e.toMessageData.toString}"
    if trace then IO.eprintln s!"[semanteq]   {msg}"
    return .incomplete msg

/-- Absolute heartbeat scope (option units) of one relevance-audit run. -/
def essentialUseGateBudget : Nat := 5000000

/-- `essentialUseAuditCore` in its own heartbeat scope, failing closed
(`.incomplete`) on runtime kills or heartbeat exhaustion. -/
def essentialUseAudit (ante : Name) (forbid : NameSet) (anteCanon : Expr)
    (goalType : Expr) (proof : Expr) : Term.TermElabM GateResult := do
  tryCatchRuntimeEx
    (withHeartbeats essentialUseGateBudget false
      (essentialUseAuditCore ante forbid anteCanon goalType proof))
    (fun e => do
      let msg := s!"essential-use audit runtime kill (fail-closed): {← e.toMessageData.toString}"
      if (← getConfig).trace then IO.eprintln s!"[semanteq]   {msg}"
      return .incomplete msg)

end SemantEq
