import Lean
import SemantEq.Config
import SemantEq.Logic
import SemantEq.Audit
import SemantEq.Structural

/-!
# The ladder's arms

Normalization with the restricted simp set, the single-bridge arms (`simp only`
at hypotheses and target, `rw … at *`), the bounded multi-step deep search
over harvested states, and the restricted library search (`exact?` with a
filtering candidate finder). Every accepting arm replays its full transform
(including discovered `bridges`) without the antecedent and fails closed on
runtime timeouts/exceptions.
-/

namespace SemantEq
open Lean Meta

/-- Add all curated plumbing lemmas to `st`, placing permutative rules
(`eq_comm`, `iff_comm`, `and_comm`, `or_comm`) at low priority (`100`) so
domain-specific Eq/Iff bridges fire first. -/
def addPlumbingTheorems (st0 : SimpTheorems) : MetaM SimpTheorems := do
  let mut st := st0
  let env ← getEnv
  for n in plumbingLemmas do
    if env.contains n then
      let prio := if permutativePlumbing.contains n then 100 else 1000
      try st ← st.addConst n (prio := prio) catch _ => pure ()
  return st

/-- The restricted normalization simp set: the `push_cast` extension, the
curated plumbing lemmas, and optionally the antecedent itself as a rewrite rule. -/
def normalizationContext (ante? : Option Name) : MetaM Simp.Context := do
  let mut st ← addPlumbingTheorems (← NormCast.pushCastExt.getTheorems)
  if let some ante := ante? then
    try st ← st.addConst ante catch _ => pure ()
  Simp.mkContext { contextual := true } (simpTheorems := #[st]) (congrTheorems := ← getSimpCongrTheorems)

/-- The `simpa` generalization: bring a fully general instance of the
antecedent into the local context, normalize both it and the target with the
restricted simp set, apply discovered `bridges` if any, then close structurally.
The antecedent-free replay includes `bridges` and fails closed on runtime kills. -/
def normalizeThenSolve (goalType : Expr) (ante : Name) (bridges : Array (Name × Bool) := #[])
    : MetaM (Option Expr) := do
  let s ← saveState
  try
    let root ← mkFreshExprMVar goalType
    let (_, g) ← root.mvarId!.intros
    let anteExpr ← mkConstWithFreshMVarLevels ante
    let anteType ← inferType anteExpr
    let g ← g.assert `h_ante anteType anteExpr
    let (anteFVar, g) ← g.intro1P
    let ctxNoAnte ← normalizationContext none
    let hyps ← g.getNondepPropHyps
    let hypsToSimp := if hyps.contains anteFVar then hyps else hyps.push anteFVar
    let (res1, _) ← try
        simpGoal g ctxNoAnte (simplifyTarget := false) (fvarIdsToSimp := hypsToSimp)
      catch _ => pure (some (#[], g), {})
    let res ← match res1 with
      | none => pure none
      | some (_, gMid) =>
        gMid.withContext do
          let mut stT ← addPlumbingTheorems (← NormCast.pushCastExt.getTheorems)
          try stT ← stT.addConst ante catch _ => pure ()
          for hfv in (← gMid.getNondepPropHyps) do
            let nm ← hfv.getUserName
            if nm != `h_ante then
              try stT ← stT.add (.fvar hfv) #[] (mkFVar hfv) catch _ => pure ()
          let ctxT ← Simp.mkContext { contextual := true } (simpTheorems := #[stT])
            (congrTheorems := ← getSimpCongrTheorems)
          try
            let (r2, _) ← simpGoal gMid ctxT (simplifyTarget := true) (fvarIdsToSimp := #[])
            pure r2
          catch _ => pure (some (#[], gMid))
    let finished ← do
      match res with
      | none => pure true
      | some (_, g') => do
        let step ← if bridges.isEmpty then pure (some g') else
          try
            let mut bst : SimpTheorems := {}
            for (lem, symm) in bridges do
              try bst ← bst.addConst lem (inv := symm) catch _ => pure ()
            let bctx ← Simp.mkContext {} (simpTheorems := #[bst])
              (congrTheorems := ← getSimpCongrTheorems)
            match ← simpGoal g' bctx (simplifyTarget := true)
                     (fvarIdsToSimp := ← g'.getNondepPropHyps) with
            | (none, _)         => pure (none : Option MVarId)
            | (some (_, g2), _) => pure (some g2)
          catch _ => pure (some g')
        match step with
        | none    => pure true
        | some gg => pure (← finishStructurally ante gg).isEmpty
    unless finished do
      restoreState s
      return none
    -- Antecedent-free replay: same normalization + bridges without the antecedent.
    -- Normal tactic failure returns `false`; runtime timeout/kill fails closed (`orTrue`).
    let vacuous ← if (← getConfig).noReplay then pure false else
      withoutModifyingState do
      orTrue <| withHeartbeats 20000 true do
        try
          let root2 ← mkFreshExprMVar goalType
          let (_, g2) ← root2.mvarId!.intros
          let ctx2 ← normalizationContext none
          let (res2a, _) ← try
              simpGoal g2 ctx2 (simplifyTarget := false) (fvarIdsToSimp := ← g2.getNondepPropHyps)
            catch _ => pure (some (#[], g2), {})
          let res2 ← match res2a with
            | none => pure none
            | some (_, g2Mid) =>
              g2Mid.withContext do
                let mut stT2 ← addPlumbingTheorems (← NormCast.pushCastExt.getTheorems)
                for hfv in (← g2Mid.getNondepPropHyps) do
                  try stT2 ← stT2.add (.fvar hfv) #[] (mkFVar hfv) catch _ => pure ()
                let ctxT2 ← Simp.mkContext { contextual := true } (simpTheorems := #[stT2])
                  (congrTheorems := ← getSimpCongrTheorems)
                try
                  let (r2b, _) ← simpGoal g2Mid ctxT2 (simplifyTarget := true) (fvarIdsToSimp := #[])
                  pure r2b
                catch _ => pure (some (#[], g2Mid))
          match res2 with
          | none => pure true
          | some (_, g2') =>
            let step2 ← if bridges.isEmpty then pure (some g2') else
              try
                let mut bst2 : SimpTheorems := {}
                for (lem, symm) in bridges do
                  try bst2 ← bst2.addConst lem (inv := symm) catch _ => pure ()
                let bctx2 ← Simp.mkContext {} (simpTheorems := #[bst2])
                  (congrTheorems := ← getSimpCongrTheorems)
                match ← simpGoal g2' bctx2 (simplifyTarget := true)
                         (fvarIdsToSimp := ← g2'.getNondepPropHyps) with
                | (none, _)          => pure (none : Option MVarId)
                | (some (_, g2''), _) => pure (some g2'')
              catch _ => pure (some g2')
            match step2 with
            | none     => pure true
            | some gg2 => pure (← structuralCore noAnteLemmas gg2).isEmpty
        catch _ => pure false
    if vacuous then
      if (← getConfig).trace then
        IO.eprintln "[semanteq]       normalize: rejected as vacuous"
      restoreState s
      return none
    let proof ← instantiateMVars root
    if proof.hasSorry || proof.hasExprMVar then
      if (← getConfig).trace then
        IO.eprintln s!"[semanteq]       normalize: hygiene reject (sorry={proof.hasSorry} mvar={proof.hasExprMVar})"
        let mvars := (proof.collectMVars {}).result
        for m in mvars do
          IO.eprintln s!"[semanteq]         unassigned ?goal : {← ppExpr (← m.getType)}"
      restoreState s
      return none
    return some proof
  catch _ =>
    restoreState s
    return none

/-- Intro binders up to (excluding) the first ordinary Prop hypothesis. -/
partial def introsToFirstPropHyp (g : MVarId) : MetaM MVarId := do
  match ← g.getType with
  | .forallE _ d _ bi =>
    if (← isProp d) && bi != .instImplicit then return g
    let (_, g') ← g.intro1P
    introsToFirstPropHyp g'
  | _ => return g

/-- Dedup key for a search state: printed target + sorted non-dependent Prop
hypothesis types. -/
def ppState (g : MVarId) : MetaM String := do
  g.withContext do
    let tgt := toString (← ppExpr (← g.getType))
    let mut hs : Array String := #[]
    for h in (← g.getNondepPropHyps) do
      hs := hs.push (toString (← ppExpr (← h.getType)))
    return tgt ++ "||" ++ String.intercalate ";" (hs.qsort (· < ·)).toList

/-- A harvest record for the deep search. -/
structure HarvestEntry where
  key     : String
  lem     : Name
  symm    : Bool
  viaSimp : Bool
  shallow : Bool

/-- Bridge application (`rw [lem] at h ⊢` via simp) with antecedent-free replay. -/
def bridgeAtHyps (goalType : Expr) (ante : Name) (lemmas : Array (Name × Bool))
    (shallow : Bool := false)
    (harvest? : Option (IO.Ref (Array HarvestEntry)) := none) : MetaM (Option Expr) := do
  let s ← saveState
  try
    let root ← mkFreshExprMVar goalType
    let g ← if shallow then introsToFirstPropHyp root.mvarId!
            else do let (_, gg) ← root.mvarId!.intros; pure gg
    let anteExpr ← mkConstWithFreshMVarLevels ante
    let g ← g.assert `h_ante (← inferType anteExpr) anteExpr
    let (_, g) ← g.intro1P
    let mut st : SimpTheorems := {}
    for (lem, symm) in lemmas do
      try st ← st.addConst lem (inv := symm) catch _ => pure ()
    let ctx ← Simp.mkContext {} (simpTheorems := #[st])
      (congrTheorems := ← getSimpCongrTheorems)
    let hyps ← g.getNondepPropHyps
    let (res, _) ← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := hyps)
    let finished ← do
      match res with
      | none => pure true
      | some (_, g') => do
        if let some ref := harvest? then
          if h : lemmas.size = 1 then
            let (lem, symm) := lemmas[0]
            let key ← ppState g'
            ref.modify (·.push { key, lem, symm, viaSimp := true, shallow })
        let step ← try
          let mut ast : SimpTheorems := {}
          ast ← ast.addConst ante
          let actx ← Simp.mkContext {} (simpTheorems := #[ast])
            (congrTheorems := ← getSimpCongrTheorems)
          match ← simpGoal g' actx (simplifyTarget := true) (fvarIdsToSimp := #[]) with
          | (none, _)         => pure (none : Option MVarId)
          | (some (_, g2), _) => pure (some g2)
        catch _ => pure (some g')
        match step with
        | none    => pure true
        | some gg => pure (← finishStructurally ante gg).isEmpty
    unless finished do
      restoreState s
      return none
    let vacuous ← if (← getConfig).noReplay then pure false else
      withoutModifyingState do
      orTrue do
        try
          let root2 ← mkFreshExprMVar goalType
          let g2 ← if shallow then introsToFirstPropHyp root2.mvarId!
                   else do let (_, gg) ← root2.mvarId!.intros; pure gg
          let hyps2 ← g2.getNondepPropHyps
          let (res2, _) ← simpGoal g2 ctx (simplifyTarget := true) (fvarIdsToSimp := hyps2)
          match res2 with
          | none => pure true
          | some (_, g2') => pure (← structuralCore noAnteLemmas g2').isEmpty
        catch _ => pure false
    if vacuous then
      restoreState s
      return none
    let proof ← instantiateMVars root
    if proof.hasSorry || proof.hasExprMVar then
      restoreState s
      return none
    return some proof
  catch _ =>
    restoreState s
    return none

/-- `rw [±lem] at *`: one-shot rewrite of target and Prop hypotheses with replay. -/
def rwStar (goalType : Expr) (ante : Name) (lem : Name) (symm : Bool)
    (shallow : Bool := false)
    (harvest? : Option (IO.Ref (Array HarvestEntry)) := none)
    (proofOverride? : Option Expr := none) : MetaM (Option Expr) := do
  let s ← saveState
  try
    let root ← mkFreshExprMVar goalType
    let g0 ← if shallow then introsToFirstPropHyp root.mvarId!
             else do let (_, g) ← root.mvarId!.intros; pure g
    let anteExpr ← mkConstWithFreshMVarLevels ante
    let g1 ← g0.assert `h_ante (← inferType anteExpr) anteExpr
    let (_, g1) ← g1.intro1P
    let lemExpr : MetaM Expr := match proofOverride? with
      | some p => pure p
      | none => mkConstWithFreshMVarLevels lem
    let rewriteStar (gIn : MVarId) : MetaM (Option (MVarId × List MVarId)) := do
      let mut gg := gIn
      let mut side : List MVarId := []
      let mut any := false
      let tgtRes ← try
          let tgt ← gg.getType
          let r ← gg.rewrite tgt (← lemExpr) symm
          pure (some (← gg.replaceTargetEq r.eNew r.eqProof, r.mvarIds))
        catch _ => pure none
      if let some (g', ms) := tgtRes then
        gg := g'; side := side ++ ms; any := true
      for h in (← gg.getNondepPropHyps) do
        let ok ← try
            let hty ← gg.withContext do instantiateMVars (← h.getType)
            let r ← gg.rewrite hty (← lemExpr) symm
            if !r.mvarIds.isEmpty then pure none
            else pure (some (← gg.replaceLocalDecl h r.eNew r.eqProof))
          catch _ => pure none
        match ok with
        | some res => gg := res.mvarId; any := true
        | none => pure ()
      return if any then some (gg, side) else none
    let some (g2, side) ← rewriteStar g1 | (do restoreState s; return none)
    if let some ref := harvest? then
      if side.isEmpty then
        let key ← ppState g2
        ref.modify (·.push { key, lem, symm, viaSimp := false, shallow })
    let remaining ← finishStructurally ante g2
    let remSide ← structuralSolve (structuralSolveLemmas ante) side
    unless (remaining ++ remSide).isEmpty do
      restoreState s
      return none
    let vacuous ← if (← getConfig).noReplay then pure false else
      withoutModifyingState do
      orTrue do
        try
          let root2 ← mkFreshExprMVar goalType
          let gr ← if shallow then introsToFirstPropHyp root2.mvarId!
                   else do let (_, g) ← root2.mvarId!.intros; pure g
          match ← rewriteStar gr with
          | none => pure false
          | some (gg, side2) =>
            let rem2 ← structuralCore noAnteLemmas gg
            let remSide2 ← structuralSolve noAnteLemmas side2
            pure (rem2 ++ remSide2).isEmpty
        catch _ => pure false
    if vacuous then
      restoreState s
      return none
    let proof ← instantiateMVars root
    if proof.hasSorry || proof.hasExprMVar then
      restoreState s
      return none
    return some proof
  catch _ =>
    restoreState s
    return none

/-- One sequence step of the deep search (`simp`). -/
def simpStepOnce (g : MVarId) (lem : Name) (symm : Bool) : MetaM (Option MVarId) := do
  try
    let mut st : SimpTheorems := {}
    st ← st.addConst lem (inv := symm)
    let ctx ← Simp.mkContext {} (simpTheorems := #[st])
      (congrTheorems := ← getSimpCongrTheorems)
    let hyps ← g.getNondepPropHyps
    match (← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := hyps)).1 with
    | none => return none
    | some (_, g') => return some g'
  catch _ => return none

/-- One sequence step of the deep search (`rw`). -/
def rwStepOnce (g : MVarId) (lem : Name) (symm : Bool) : MetaM (Option MVarId) := do
  try
    let mut gg := g
    let mut any := false
    let t ← try
        let tgt ← gg.getType
        let r ← gg.rewrite tgt (← mkConstWithFreshMVarLevels lem) symm
        if r.mvarIds.isEmpty then pure (some (← gg.replaceTargetEq r.eNew r.eqProof))
        else pure none
      catch _ => pure none
    if let some g' := t then
      gg := g'; any := true
    for h in (← gg.getNondepPropHyps) do
      let o ← try
          let hty ← gg.withContext do instantiateMVars (← h.getType)
          let r ← gg.rewrite hty (← mkConstWithFreshMVarLevels lem) symm
          if r.mvarIds.isEmpty then pure (some (← gg.replaceLocalDecl h r.eNew r.eqProof))
          else pure none
        catch _ => pure none
      if let some res := o then
        gg := res.mvarId; any := true
    return if any then some gg else none
  catch _ => return none

/-- Runtime-safe single step. -/
def stepSafe (viaSimp : Bool) (g : MVarId) (lem : Name) (symm : Bool)
    : MetaM (Option MVarId) :=
  tryCatchRuntimeEx
    (if viaSimp then simpStepOnce g lem symm else rwStepOnce g lem symm)
    (fun _ => return none)

/-- Run one path of the deep search. -/
def runDeepPath (goalType : Expr) (ante : Name)
    (path : List (Name × Bool × Bool)) (shallow : Bool) : MetaM (Option Expr) := do
  let s ← saveState
  let r ← tryCatchRuntimeEx (do
      let root ← mkFreshExprMVar goalType
      let g0 ← if shallow then introsToFirstPropHyp root.mvarId!
               else do let (_, g) ← root.mvarId!.intros; pure g
      let anteExpr ← mkConstWithFreshMVarLevels ante
      let g1 ← g0.assert `h_ante (← inferType anteExpr) anteExpr
      let (_, g1) ← g1.intro1P
      let mut gg := g1
      let mut ok := true
      for (lem, symm, viaSimp) in path do
        match ← stepSafe viaSimp gg lem symm with
        | some g' => gg := g'
        | none => ok := false; break
      if !ok then pure none
      else do
      let afterAnte ← (do
        try
          let mut ast : SimpTheorems := {}
          ast ← ast.addConst ante
          let actx ← Simp.mkContext {} (simpTheorems := #[ast])
            (congrTheorems := ← getSimpCongrTheorems)
          match ← simpGoal gg actx (simplifyTarget := true) (fvarIdsToSimp := #[]) with
          | (none, _)         => pure (none : Option MVarId)
          | (some (_, g2), _) => pure (some g2)
        catch _ => pure (some gg))
      let closedByStructural ← match afterAnte with
        | none => pure true
        | some gg2 => pure (← finishStructurally ante gg2).isEmpty
      if !closedByStructural then do
        if (← getConfig).trace then
          let show1 := fun (t : Name × Bool × Bool) =>
            let (l, sy, v) := t
            (if v then "simp " else "rw ") ++ (if sy then "← " else "") ++ toString l
          IO.eprintln s!"[deep]   fired-but-unclosed: {path.map show1}"
        pure none
      else do
        let vac ← if (← getConfig).noReplay then pure false else
          tryCatchRuntimeEx (withoutModifyingState do
            let r2 ← mkFreshExprMVar goalType
            let g2init ← if shallow then introsToFirstPropHyp r2.mvarId!
                         else do let (_, g) ← r2.mvarId!.intros; pure g
            let mut g2 := g2init
            let mut ok2 := true
            for (lem, symm, viaSimp) in path do
              match ← stepSafe viaSimp g2 lem symm with
              | some g' => g2 := g'
              | none => ok2 := false; break
            if !ok2 then pure false
            else pure (← structuralCore noAnteLemmas g2).isEmpty)
            (fun _ => pure true)
        if vac then pure none
        else do
          let proof ← instantiateMVars root
          if proof.hasSorry || proof.hasExprMVar then pure none
          else pure (some proof))
    (fun _ => pure none)
  if r.isNone then restoreState s
  return r

/-- Bounded multi-step deep search over harvested states. -/
def deepSearchLoop (goalType : Expr) (ante : Name)
    (harvest : Array HarvestEntry) (step2Entries : Array (Name × Bool))
    (nLemmaCap nStateCap levelBudget maxDepth : Nat)
    : MetaM (Option (Expr × Nat)) := do
  let trace := (← getConfig).trace
  let rebuild (path : List (Name × Bool × Bool)) (shallow : Bool)
      : MetaM (Option MVarId) := do
    tryCatchRuntimeEx (do
        let root ← mkFreshExprMVar goalType
        let g0 ← if shallow then introsToFirstPropHyp root.mvarId!
                 else do let (_, g) ← root.mvarId!.intros; pure g
        let anteExpr ← mkConstWithFreshMVarLevels ante
        let g1 ← g0.assert `h_ante (← inferType anteExpr) anteExpr
        let (_, g1) ← g1.intro1P
        let mut gg := g1
        let mut ok := true
        for (lem, symm, viaSimp) in path do
          match ← stepSafe viaSimp gg lem symm with
          | some g' => gg := g'
          | none => ok := false; break
        pure (if ok then some gg else none))
      (fun _ => pure none)
  let seenRef ← IO.mkRef (#[] : Array String)
  for sh in [true, false] do
    let k? ← tryCatchRuntimeEx (withoutModifyingState do
        let root ← mkFreshExprMVar goalType
        let g0 ← if sh then introsToFirstPropHyp root.mvarId!
                 else do let (_, g) ← root.mvarId!.intros; pure g
        let anteExpr ← mkConstWithFreshMVarLevels ante
        let g1 ← g0.assert `h_ante (← inferType anteExpr) anteExpr
        let (_, g1) ← g1.intro1P
        some <$> ppState g1)
      (fun _ => pure none)
    if let some k := k? then seenRef.modify (·.push k)
  let mut frontier : Array (List (Name × Bool × Bool) × Bool) := #[]
  for h in harvest do
    if frontier.size ≥ nStateCap then break
    unless (← seenRef.get).contains h.key do
      seenRef.modify (·.push h.key)
      frontier := frontier.push ([(h.lem, h.symm, h.viaSimp)], h.shallow)
  if trace then
    IO.eprintln s!"[deep] harvest {harvest.size} fired arms → frontier       {frontier.size} (cap {nStateCap})"
  let winnerRef ← IO.mkRef (none : Option (Expr × Nat))
  let mut level := 2
  while level ≤ maxDepth && !frontier.isEmpty do
    let nextRef ← IO.mkRef (#[] : Array (List (Name × Bool × Bool) × Bool))
    let frontierNow := frontier
    let _ ← tryCatchRuntimeEx (withHeartbeats levelBudget false do
        for (path, shallow) in frontierNow do
          if (← winnerRef.get).isSome then break
          let some st ← rebuild path shallow | continue
          let last := path.getLast!
          for (l2, s2) in step2Entries.toList.take nLemmaCap do
            if (← winnerRef.get).isSome then break
            unless l2 == last.1 && s2 != last.2.1 do
              for v2 in [true, false] do
                if (← winnerRef.get).isSome then break
                let key? ← tryCatchRuntimeEx (withoutModifyingState do
                    match ← stepSafe v2 st l2 s2 with
                    | some g' => some <$> ppState g'
                    | none => pure none)
                  (fun _ => pure none)
                if let some key := key? then
                  unless (← seenRef.get).contains key do
                    seenRef.modify (·.push key)
                    let newPath := path ++ [(l2, s2, v2)]
                    match ← runDeepPath goalType ante newPath shallow with
                    | some prf => winnerRef.set (some (prf, newPath.length))
                    | none =>
                      if (← nextRef.get).size < nStateCap then
                        nextRef.modify (·.push (newPath, shallow))
        pure true)
      (fun _ => pure true)
    if let some w ← winnerRef.get then
      if trace then
        IO.eprintln s!"[deep] closed at depth {w.2}"
      return some w
    frontier ← nextRef.get
    if trace then
      IO.eprintln s!"[deep] level {level} done, next frontier {frontier.size}"
    level := level + 1
  return none

open LibrarySearch in
/-- Restricted candidate finder for `exact?`. -/
def restrictedFinder (ante : Name) (ty : Expr) : MetaM (Array (Name × DeclMod)) := do
  let cands ← libSearchFindDecls ty
  let cands ← cands.filterM fun (n, _) => do
    if n == ante || structuralWhitelist.contains n || plumbingLemmas.contains n then
      return true
    eqIffConclusioned n
  let anteFirst : Array (Name × DeclMod) := #[(ante, .none), (ante, .mp), (ante, .mpr)]
  return anteFirst ++ cands

open LibrarySearch in
/-- Restricted library search (`exact?`) with per-candidate proof & ex-falso audit. -/
def restrictedSearch (preSearchEnv : Environment) (goalType : Expr) (ante : Name)
    (leavePercentHeartbeats : Nat := 10) : MetaM (Option (Expr × String)) := do
  let s ← saveState
  try
    let root := (← mkFreshExprMVar goalType).mvarId!
    let (_, goal) ← root.intros
    let cfg : ApplyConfig := { allowSynthFailures := true }
    if (← getConfig).trace then
      let ctx ← readThe Core.Context
      let now ← IO.getNumHeartbeats
      IO.eprintln s!"[exact?] scope: init={ctx.initHeartbeats} max={ctx.maxHeartbeats} now={now} spent={now - ctx.initHeartbeats}"
    let shouldAbort ← mkHeartbeatCheck leavePercentHeartbeats
    let candidates ← goal.withContext <| librarySearchSymm (restrictedFinder ante) goal
    if (← getConfig).trace then
      IO.eprintln s!"[exact?] candidates collected: {candidates.size}"
    for c in candidates do
      if ← shouldAbort then break
      let rem? ← tryCatch (do
          let ((goal, mctx), (name, mod)) := c
          setMCtx mctx
          let lem ← mkLibrarySearchLemma name mod
          let newGoals ← goal.apply lem cfg
          let rem ← try
              LibrarySearch.solveByElim [] (exfalso := false) newGoals (maxDepth := 6)
            catch _ => pure newGoals
          pure (some rem))
        (fun _ => pure none)
      match rem? with
      | some [] =>
        let proof ← instantiateMVars (mkMVar root)
        if (← auditProof preSearchEnv ante proof).isNone
            && (← exFalsoVacuous? preSearchEnv ante proof).isNone then
          restoreState s
          return some (proof, "restricted exact?")
        restoreState s
      | some _ => restoreState s
      | none => restoreState s
    restoreState s
    return none
  catch e =>
    if (← getConfig).trace then
      IO.eprintln s!"[exact?] swallowed exception: {← e.toMessageData.toString}"
    restoreState s
    return none
end SemantEq
