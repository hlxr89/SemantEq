import Lean
import SemantEq.Statement
import SemantEq.Gate
import SemantEq.Repackage
import SemantEq.Config
import SemantEq.Logic

/-!
# Bidirectional implication search

Each direction is judged in its own proving environment (`Context.lean`): the
antecedent statement is present as a named theorem, the target statement is
absent, and the goal is the target's statement type. Deriving the target from
the antecedent therefore means using the antecedent's name, the only
sanctioned way a proof may depend on a `sorry`-backed constant.

Every accepted proof passes:
* `auditProof` (local axiom ban, transitive axiom check on local theorems,
  pre-search vs proof-time internal detail expansion, module-level grading),
* `exFalsoVacuous?` (all-polarity ex-falso ban and negated-goal polarity check),
* `essentialUseAudit` (fail-closed three-way `GateResult`),
* kernel `env0.addDecl` verification of `P → Q` in the clean pre-statement
  environment (with `collectAxioms ⊆ {propext, Quot.sound, Classical.choice}`),
* `detectInvolutionDuality` (flags non-simple antecedent instantiations).
-/

namespace SemantEq
open Lean Elab

/-- Result of kernel-checking an implication proof `P → Q` via `env0.addDecl`. -/
structure KernelReplayResult where
  verified  : Bool := false
  axioms    : Array String := #[]
  implType  : String := ""
  proofTerm : String := ""
  error     : String := ""
  deriving Inhabited

instance : ToJson KernelReplayResult where
  toJson k := Json.mkObj
    [ ("verified", Json.bool k.verified)
    , ("axioms", Json.arr (k.axioms.map Json.str))
    , ("implType", Json.str k.implType)
    , ("proofTerm", Json.str k.proofTerm)
    , ("error", Json.str k.error) ]

/-- Outcome of trying to prove one implication direction. -/
structure DirectionOutcome where
  closed                : Bool := false
  /-- Wall-clock time of this direction's search and audits, in milliseconds. -/
  elapsedMs             : Nat := 0
  /-- The closer (script or search step) that closed the goal. -/
  script                : String := ""
  /-- Did the proof term actually reach the antecedent constant? -/
  anteUsed              : Bool := false
  /-- The goal is a definitional tautology (`rfl`-closable). -/
  goalDefeqTrue         : Bool := false
  /-- False whenever an audit gate hit a cap, exception, or heartbeat limit. -/
  auditComplete         : Bool := true
  auditIncompleteReason : String := ""
  /-- True when the proof instantiated the antecedent on non-simple arguments. -/
  dualityFlagged        : Bool := false
  dualityFlags          : Array String := #[]
  /-- Kernel `addDecl` verification of `P → Q` in clean `env0`. -/
  kernelReplay          : KernelReplayResult := {}
  /-- Pretty-printed proof term (truncated when very large). -/
  proof                 : String := ""
  /-- Constants the proof term actually depends on. -/
  usedConstants         : Array String := #[]
  /-- Attempts whose proof was rejected by an audit, with the reason. -/
  rejectedScripts       : Array String := #[]
  /-- Attempts that produced no proof at all. -/
  failedScripts         : Array String := #[]
  /-- The discovered lemma pool of this direction. -/
  discovered            : Array String := #[]
  /-- Number of composed pool-lemma steps in the winning arm. -/
  bridgeDepth           : Nat := 0
  /-- Rejected proof terms (truncated), paired with `rejectedScripts` by index. -/
  rejectedProofs        : Array String := #[]

instance : ToJson DirectionOutcome where
  toJson d := Json.mkObj
    [ ("closed", Json.bool d.closed)
    , ("script", Json.str d.script)
    , ("anteUsed", Json.bool d.anteUsed)
    , ("elapsedMs", Lean.ToJson.toJson d.elapsedMs)
    , ("goalDefeqTrue", Json.bool d.goalDefeqTrue)
    , ("auditComplete", Json.bool d.auditComplete)
    , ("auditIncompleteReason", Json.str d.auditIncompleteReason)
    , ("dualityFlagged", Json.bool d.dualityFlagged)
    , ("dualityFlags", Json.arr (d.dualityFlags.map Json.str))
    , ("kernelReplay", toJson d.kernelReplay)
    , ("proof", Json.str d.proof)
    , ("usedConstants", Json.arr (d.usedConstants.map Json.str))
    , ("rejectedScripts", Json.arr (d.rejectedScripts.map Json.str))
    , ("failedScripts", Json.arr (d.failedScripts.map Json.str))
    , ("discovered", Json.arr (d.discovered.map Json.str))
    , ("rejectedProofs", Json.arr (d.rejectedProofs.map Json.str))
    , ("bridgeDepth", Json.num d.bridgeDepth) ]

/-- One discovered rewrite candidate. -/
structure PoolEntry where
  lem    : Name
  symm   : Bool
  rfl?   : Bool := false
  probe  : Nat := 0
  origin : String := "rw"
  rank   : Nat := 0
  bothSides : Bool := false
  perm   : Bool := false
  inst?  : Option Expr := none
  deriving Repr

/-- Orientation-sensitive dedup key (`!f`/`!s` suffix). -/
def PoolEntry.key (e : PoolEntry) : Name :=
  e.lem.appendAfter (if e.symm then "!s" else "!f")

/-- Is this rewrite permutative in Lean's own sense? -/
def permOfLemma (lem : Name) (symm : Bool) : MetaM Bool := do
  try
    let ts ← Meta.mkSimpTheoremFromConst lem (post := true) (inv := symm)
    pure ((ts.map (·.perm)).any id)
  catch _ => pure false

/-- Order of the discovered pool. -/
def PoolEntry.rankKey (e : PoolEntry) : Nat × Nat × Nat × Nat :=
  ( if e.perm then 0 else 1
  , e.rank
  , e.probe
  , match e.origin with | "b-g" => 1 | _ => 2 )

/-- Lexicographic `<` on `rankKey`. -/
def PoolEntry.rankLt (a b : PoolEntry) : Bool :=
  let (a1, a2, a3, a4) := a.rankKey
  let (b1, b2, b3, b4) := b.rankKey
  if a1 != b1 then a1 < b1
  else if a2 != b2 then a2 < b2
  else if a3 != b3 then a3 < b3
  else a4 < b4

/-- Run a `TermElabM` action in a given environment. -/
def runTermElabM (env : Environment) (opts : Options) (x : Term.TermElabM α) : IO α :=
  runMetaM env opts x.run'

/-- Elaborate one tactic script against `goalType`. -/
def tryScriptE (goalType : Expr) (script : String) (withMessage : Bool := true)
    : Term.TermElabM (Except String Expr) := do
  let indented := String.intercalate "\n" ((script.splitOn "\n").map ("  " ++ ·))
  let src := s!"by\n{indented}"
  match Parser.runParserCategory (← getEnv) `term src with
  | .error e => return .error s!"PARSE: {e}"
  | .ok stx =>
    try
      withTheReader Core.Context (fun c => { c with fileMap := .ofString src }) do
      Term.withoutErrToSorry do
        let proof ← Term.elabTermEnsuringType stx goalType
        Term.synthesizeSyntheticMVarsNoPostponing
        let proof ← instantiateMVars proof
        if proof.hasSorry then return .error "ELAB: proof contains sorry"
        if proof.hasExprMVar then return .error "ELAB: unsolved metavariables"
        return .ok proof
    catch e =>
      if withMessage then return .error s!"ELAB: {← e.toMessageData.toString}"
      else return .error "ELAB"

/-- Try one tactic script against `goalType`. -/
def tryScript (goalType : Expr) (script : String) : Term.TermElabM (Option Expr) :=
  (·.toOption) <$> tryScriptE goalType script (withMessage := false)

/-- Does `proof` reach the constant `target`? Expands environment-local
constants with `allowOpaque := true` through the kernel environment. -/
partial def usesConstant (env : Environment) (target : Name) (proof : Expr) : Bool :=
  go proof.getUsedConstantsAsSet.toList {}
where
  go : List Name → NameSet → Bool
  | [], _ => false
  | c :: rest, visited =>
    if c == target then
      true
    else if visited.contains c then
      go rest visited
    else if isLocalConst env c then
      let extra := ((valueOf? env c (allowOpaque := true)).map (·.getUsedConstantsAsSet.toList)).getD []
      go (extra ++ rest) (visited.insert c)
    else
      go rest (visited.insert c)

/-- One ladder attempt: a label and an action producing a proof of the goal type. -/
structure Attempt where
  label : String
  run   : Term.TermElabM (Option Expr)

/-- Render a pool entry as a `rw`/`simp only` rule token. -/
def PoolEntry.arrow (e : PoolEntry) : String :=
  if e.symm then s!"← {e.lem}" else s!"{e.lem}"

/-- The `simp only [ℓ] at hyps` arm of one pool entry. -/
def simpArm (goalType : Expr) (ante : Name) (e : PoolEntry)
    (harvest? : Option (IO.Ref (Array HarvestEntry)) := none) : Attempt :=
  let pairs := #[(e.lem, e.symm)]
  ⟨s!"simp only [{e.arrow}] at hyps/h_ante; simp only [{ante}]; <structural close>",
    do match ← Meta.MetaM.run' (bridgeAtHyps goalType ante pairs (shallow := true)
                  (harvest? := harvest?)) with
       | some p => pure (some p)
       | none => Meta.MetaM.run' (bridgeAtHyps goalType ante pairs (harvest? := harvest?))⟩

/-- Multi-entry normalization arm with all discovered bridges. -/
def normalizeArm (goalType : Expr) (ante : Name) (entries : Array PoolEntry) : Attempt :=
  let rules := ", ".intercalate (entries.toList.map (·.arrow))
  ⟨s!"normalize (plumbing/cast); simp only [{rules}] at hyps; <structural close>",
    Meta.MetaM.run' (normalizeThenSolve goalType ante
      (bridges := entries.map fun e => (e.lem, e.symm)))⟩

/-- Bridge discovery for one statement. -/
def discoverHypBridges (stmtType : Expr) (forbid : NameSet) (origin : String)
    (moduleRef : Meta.LazyDiscrTree.ModuleDiscrTreeRef (Name × Meta.Rewrites.RwDirection))
    (maxProbes : Nat := 6)
    (maxOut : Nat := 160) : Term.TermElabM (Array PoolEntry) := do
  try
    Meta.forallTelescope stmtType fun xs body => do
      let mut baseProbes : Array (Expr × Bool) := #[(body, true)]
      for x in xs do
        if baseProbes.size ≥ maxProbes then break
        let xty ← Meta.inferType x
        if ← Meta.isProp xty then
          baseProbes := baseProbes.push (xty, true)
      let mut expanded := baseProbes
      for (probe, _) in baseProbes do
        if expanded.size ≥ 2 * maxProbes then break
        let inner ← Meta.forallTelescope probe fun _ pb => pure pb
        match inner.getAppFn.constName?.getD .anonymous, inner.getAppArgs with
        | ``Iff, #[a, b] => expanded := (expanded.push (a, true)).push (b, true)
        | ``And, #[a, b] => expanded := (expanded.push (a, true)).push (b, true)
        | ``Not, #[a] => expanded := expanded.push (a, true)
        | _, _ => pure ()
      let mut probes := expanded
      let mut stopIdx := xs.size
      for k in [0:xs.size] do
        let decl ← xs[k]!.fvarId!.getDecl
        if (← Meta.isProp decl.type) && decl.binderInfo != .instImplicit then
          stopIdx := k
          break
      if stopIdx < xs.size then
        let stopped ← Meta.mkForallFVars (xs.extract stopIdx xs.size) body
        probes := #[(stopped, false)] ++ probes
      let mut seen : NameSet := {}
      let mut out : Array PoolEntry := #[]
      for probeIdx in [0:probes.size] do
        let (probe, tele) := probes[probeIdx]!
        if out.size ≥ maxOut then break
        let hits ← try
          withHeartbeats probeBudget false <|
            if tele then
              Meta.forallTelescope probe fun _ pbody => do
                let goal ← Meta.mkFreshExprMVar pbody
                let db := (← getConfig).discoveryBudget
                Meta.Rewrites.findRewrites #[] moduleRef goal.mvarId! pbody
                  (forbidden := forbid)
                  (side := .none) (stopAtRfl := false)
                  (max := if probeIdx ≤ 1 then db else db / 4)
                  (leavePercentHeartbeats := 10)
            else do
              let goal ← Meta.mkFreshExprMVar probe
              let db := (← getConfig).discoveryBudget
              Meta.Rewrites.findRewrites #[] moduleRef goal.mvarId! probe
                (forbidden := forbid)
                (side := .none) (stopAtRfl := false)
                (max := if probeIdx ≤ 1 then db else db / 4)
                (leavePercentHeartbeats := 10)
        catch _ => pure []
        let mut rank := 0
        for r in hits do
          if out.size ≥ maxOut then break
          let some lem := r.expr.getAppFn.constName? | continue
          rank := rank + 1
          if r.rfl? then
            if probeIdx ≤ 1 then
              out := out.push { lem, symm := r.symm, rfl? := true, probe := probeIdx, origin, rank }
            continue
          if ← concretePattern lem r.symm then continue
          let e : PoolEntry :=
            { lem, symm := r.symm, probe := probeIdx, origin, rank }
          unless seen.contains e.key do
            seen := seen.insert e.key
            out := out.push e
      return out
  catch e =>
    if (← getConfig).trace then
      IO.eprintln s!"[semanteq]   hyp-bridge discovery error: {← e.toMessageData.toString}"
    return #[]

/-- The pair-directed transport lane. -/
def discoverTransport (refStmt candStmt : Expr) (forbid : NameSet)
    (moduleRef : Meta.LazyDiscrTree.ModuleDiscrTreeRef (Name × Meta.Rewrites.RwDirection))
    : MetaM (Array PoolEntry) := do
  let anchorsOf (stmt : Expr) : MetaM (Array Expr) :=
    Meta.forallTelescope stmt fun xs body => do
      let closed (e : Expr) : Bool := !xs.any (fun x => e.containsFVar x.fvarId!)
      let mut out : Array Expr := #[]
      if closed body then out := out.push body
      if let some inner := body.not? then
        if closed inner then out := out.push inner
      pure out
  let ra ← anchorsOf refStmt
  let ca ← anchorsOf candStmt
  if ra.isEmpty || ca.isEmpty then return #[]
  let mut cands : Array Name := #[]
  let mut seenC : NameSet := {}
  for a in ra ++ ca do
    for (n, _, _) in ← Meta.Rewrites.rwFindDecls moduleRef a do
      unless seenC.contains n || forbid.contains n do
        seenC := seenC.insert n
        cands := cands.push n
  let sides (concl : Expr) : Option (Expr × Expr) :=
    if let some (l, r) := concl.iff? then some (l, r)
    else if let some (_, l, r) := concl.eq? then some (l, r)
    else none
  let mut out : Array PoolEntry := #[]
  for lem in cands do
    if out.size ≥ 6 then break
    let inst? ← withoutModifyingState do
      try
        let f ← Meta.mkConstWithFreshMVarLevels lem
        let (args, binfos, concl) ← Meta.forallMetaTelescope (← Meta.inferType f)
        let some (l, r) := sides concl | pure none
        let tryPairing (x y : Expr) : MetaM Bool := do
          if ← Meta.isDefEq l x then Meta.isDefEq r y else pure false
        let mut anchored := false
        for aR in ra do
          for aC in ca do
            unless anchored do
              if ← (do let s ← saveState
                       if ← tryPairing aR aC then pure true
                       else do restoreState s
                               let s2 ← saveState
                               if ← tryPairing aC aR then pure true
                               else do restoreState s2; pure false) then
                anchored := true
        unless anchored do pure ()
        if !anchored then pure none else do
        let mut ok := true
        for h : i in [0:args.size] do
          let a := args[i]
          unless ← a.mvarId!.isAssigned do
            if binfos[i]! == .instImplicit then
              let aTy ← instantiateMVars (← a.mvarId!.getType)
              match ← Meta.trySynthInstance aTy with
              | .some v => unless ← Meta.isDefEq a v do ok := false
              | _ => ok := false
            else
              ok := false
        if !ok then pure none else do
        let e ← instantiateMVars (mkAppN f args)
        if e.hasExprMVar || e.hasSorry then pure none
        else pure (some e)
      catch _ => pure none
    if let some e := inst? then
      out := out.push { lem, symm := false, origin := "transport", inst? := some e }
  return out

/-- Inline any local constant present in `srcEnv` (or `fallbackEnv?`) but
missing from `baseEnv` (other than `keepName?`) so that a proof term can be
kernel-checked directly inside clean `baseEnv`. -/
partial def inlineMissingLocals (baseEnv srcEnv : Environment)
    (keepName? : Option Name) (e : Expr) (fallbackEnv? : Option Environment := none)
    (fuel : Nat := 16) : Except String Expr := do
  if fuel == 0 then return e
  let mut changed := false
  let mut err? : Option String := none
  let findInfo (c : Name) : Option ConstantInfo :=
    srcEnv.toKernelEnv.find? c <|> srcEnv.find? c
    <|> (fallbackEnv?.bind fun fe => fe.toKernelEnv.find? c <|> fe.find? c)
  let rec go : Expr → Expr
    | .const c us =>
      if keepName? == some c || baseEnv.contains c then
        .const c us
      else
        match findInfo c with
        | some info =>
          match info.value? (allowOpaque := true) with
          | some v => v.instantiateLevelParams info.levelParams us
          | none => .const c us
        | none => .const c us
    | .app f a => .app (go f) (go a)
    | .lam n t b bi => .lam n (go t) (go b) bi
    | .forallE n t b bi => .forallE n (go t) (go b) bi
    | .letE n t v b nd => .letE n (go t) (go v) (go b) nd
    | .mdata m b => .mdata m (go b)
    | .proj s i b => .proj s i (go b)
    | other => other
  let e' := go e
  if e' != e then changed := true
  if changed then
    inlineMissingLocals baseEnv srcEnv keepName? e' fallbackEnv? (fuel - 1)
  else
    for c in e'.getUsedConstants do
      if keepName? != some c && !baseEnv.contains c then
        err? := some s!"constant '{c}' missing from clean pre-statement env0"
    match err? with
    | some msg => .error msg
    | none => .ok e'

/-- Collect all distinct universe-level lists at which `ante` appears in `e`. -/
private partial def collectAnteUses (ante : Name) (e : Expr) : Array (List Level) := Id.run do
  let mut out : Array (List Level) := #[]
  let rec visit : Expr → StateM (Array (List Level)) Unit
    | .const c us => do
      if c == ante then
        modify fun acc => if acc.any (· == us) then acc else acc.push us
    | .app f a => do visit f; visit a
    | .lam _ t b _ => do visit t; visit b
    | .forallE _ t b _ => do visit t; visit b
    | .letE _ t v b _ => do visit t; visit v; visit b
    | .mdata _ b => visit b
    | .proj _ _ b => visit b
    | _ => pure ()
  let (_, res) := (visit e).run out
  return res

/-- Kernel-check an implication proof `P → Q` via `env0.addDecl`:
runs inside clean pre-statement `env0` (where neither statement exists),
abstracts `ante` into a lambda binder `h_ante : P`, submits the resulting
`Declaration.thmDecl` to the Lean kernel, verifies
`collectAxioms ⊆ {propext, Quot.sound, Classical.choice}` (zero `sorryAx`),
and serializes the full implication type and explicit proof term. -/
def verifyImplicationKernel (env0 fullEnv postEnv : Environment) (opts : Options)
    (ante : Name) (anteRawType : Expr) (anteLevelParams : List Name)
    (goalType : Expr) (proof : Expr) : IO KernelReplayResult := do
  let proofInlined ← match inlineMissingLocals env0 postEnv (some ante) proof (some fullEnv) with
    | .ok p => pure p
    | .error err => return { verified := false, error := err }
  let goalInlined ← match inlineMissingLocals env0 postEnv none goalType (some fullEnv) with
    | .ok g => pure g
    | .error err => return { verified := false, error := err }
  let anteTyInlined ← match inlineMissingLocals env0 postEnv none anteRawType (some fullEnv) with
    | .ok t => pure t
    | .error err => return { verified := false, error := err }
  let anteUses := collectAnteUses ante proofInlined
  if anteUses.isEmpty then
    return { verified := false, error := "antecedent does not occur in inlined proof term" }
  try
    runMetaM env0 opts do
      let rec buildImpl (idx : Nat) (fvars : Array Expr) (pairs : Array (List Level × Expr))
          : Meta.MetaM (Expr × Expr) := do
        if h : idx < anteUses.size then
          let us := anteUses[idx]
          let hypTy := anteTyInlined.instantiateLevelParams anteLevelParams us
          Meta.withLocalDeclD ((`h_ante).appendIndexAfter idx) hypTy fun fv =>
            buildImpl (idx + 1) (fvars.push fv) (pairs.push (us, fv))
        else
          let body := proofInlined.replace fun
            | .const c us =>
              if c == ante then
                match pairs.find? (fun p => p.1 == us) with
                | some (_, fv) => some fv
                | none => none
              else none
            | _ => none
          let implProof ← Meta.mkLambdaFVars fvars body
          let implType ← Meta.mkForallFVars fvars goalInlined
          return (implType, implProof)
      let (implType, implProof) ← buildImpl 0 #[] #[]
      let lpState := collectLevelParams (collectLevelParams {} implType) implProof
      let levelParams := lpState.params.toList
      let checkName := `_se_kernel_check
      Lean.addDecl (Declaration.thmDecl {
        name := checkName
        levelParams
        type := implType
        value := implProof
      })
      let axs ← Lean.collectAxioms checkName
      for a in axs do
        unless isStdAxiom a do
          return { verified := false
                   axioms := axs.map (·.toString)
                   error := s!"kernel-checked implication uses forbidden axiom '{a}'" }
      let implTypePP := toString (← Meta.ppExpr implType)
      let proofTermPP ← withOptions (fun o =>
          (o.setBool `pp.explicit true).setBool `pp.universes true) do
        return toString (← Meta.ppExpr implProof)
      return {
        verified := true
        axioms := axs.map (·.toString)
        implType := implTypePP
        proofTerm := proofTermPP
      }
  catch e =>
    return { verified := false, error := s!"kernel addDecl failed: {e}" }

/-- Kernel-check `ExactMatch` / `DefEq` in both directions (`fun h => h`) via `env0.addDecl`. -/
def verifyDefEqKernel (env0 fullEnv : Environment) (opts : Options)
    (refExpr candExpr : Expr) : IO (KernelReplayResult × KernelReplayResult) := do
  let checkOne (fromE toE : Expr) : IO KernelReplayResult := do
    let fromInl ← match inlineMissingLocals env0 fullEnv none fromE with
      | .ok e => pure e
      | .error err => return { verified := false, error := err }
    let toInl ← match inlineMissingLocals env0 fullEnv none toE with
      | .ok e => pure e
      | .error err => return { verified := false, error := err }
    try
      runMetaM env0 opts do
        let (implType, implProof) ← Meta.withLocalDeclD `h_ante fromInl fun fv => do
          pure (← Meta.mkForallFVars #[fv] toInl, ← Meta.mkLambdaFVars #[fv] fv)
        let lpState := collectLevelParams (collectLevelParams {} implType) implProof
        let levelParams := lpState.params.toList
        let checkName := `_se_kernel_defeq_check
        Lean.addDecl (Declaration.thmDecl {
          name := checkName
          levelParams
          type := implType
          value := implProof
        })
        let axs ← Lean.collectAxioms checkName
        for a in axs do
          unless isStdAxiom a do
            return { verified := false
                     axioms := axs.map (·.toString)
                     error := s!"kernel defEq check uses forbidden axiom '{a}'" }
        let implTypePP := toString (← Meta.ppExpr implType)
        let proofTermPP ← withOptions (fun o =>
            (o.setBool `pp.explicit true).setBool `pp.universes true) do
          return toString (← Meta.ppExpr implProof)
        return {
          verified := true
          axioms := axs.map (·.toString)
          implType := implTypePP
          proofTerm := proofTermPP
        }
    catch e =>
      return { verified := false, error := s!"kernel defEq addDecl failed: {e}" }
  return (← checkOne refExpr candExpr, ← checkOne candExpr refExpr)

/-- Run `attempts` in order; every closing proof is audited by `auditProof`,
`exFalsoVacuous?`, `essentialUseAudit`, kernel `addDecl` verification, and
`detectInvolutionDuality`. -/
def proveGoal (env0 fullEnv env : Environment) (opts : Options) (ante : Name)
    (anteRawType : Expr) (anteLevelParams : List Name)
    (forbid : NameSet) (anteCanon : Expr)
    (goalType : Expr) (attempts : Array Attempt)
    (gateCache : IO.Ref (Option GateResult)) : IO DirectionOutcome := do
  let trace := (← getConfig).trace
  let preSearchEnv := env.setExporting false
  let cachedEssentialUse (proof : Expr) : Term.TermElabM GateResult := do
    match ← gateCache.get with
    | some v => pure v
    | none =>
      let v ← essentialUseAudit ante forbid anteCanon goalType proof
      gateCache.set (some v)
      pure v
  let mut rejectedScripts : Array String := #[]
  let mut failedScripts : Array String := #[]
  let mut rejectedProofs : Array String := #[]
  for attempt in attempts do
    let t0 ← IO.monoMsNow
    let mut escaped := false
    let outcome? : Option (Except (Bool × String) DirectionOutcome) ← try
      let r : Option (Except (Bool × String) DirectionOutcome) ← runTermElabM env opts do
        match ← attempt.run with
        | none => pure none
        | some proof =>
          let postEnv ← getEnv
          let auditRes : Except (Bool × String) Unit ← do
            match ← Meta.MetaM.run' (auditProof preSearchEnv ante proof) with
            | some r => pure (Except.error (false, r))
            | none =>
              match ← Meta.MetaM.run' (exFalsoVacuous? preSearchEnv ante proof) with
              | some r => pure (Except.error (false, r))
              | none =>
                match ← cachedEssentialUse proof with
                | .pass => pure (Except.ok ())
                | .reject r => pure (Except.error (false, r))
                | .incomplete r => pure (Except.error (true, r))
          match auditRes with
          | Except.error (true, incReason) =>
            pure <| some <| Except.error (true, incReason)
          | Except.error (false, reason) =>
            let pp := toString (← Meta.ppExpr proof)
            let pp := if pp.length > 400 then takeChars pp 400 ++ " …[truncated]" else pp
            pure <| some <| Except.error (false, s!"{attempt.label} ({reason})\u0000{pp}")
          | Except.ok () =>
            let kr ← liftM (m := IO) <|
              verifyImplicationKernel env0 fullEnv postEnv opts ante anteRawType anteLevelParams goalType proof
            if !kr.verified then
              let pp := toString (← Meta.ppExpr proof)
              let pp := if pp.length > 400 then takeChars pp 400 ++ " …[truncated]" else pp
              pure <| some <| Except.error (false, s!"{attempt.label} (kernel check failed: {kr.error})\u0000{pp}")
            else
              let dualityFlags ← Meta.MetaM.run' (detectInvolutionDuality preSearchEnv ante proof)
              let dualityFlagged := !dualityFlags.isEmpty
              let bridgeDepth : Nat :=
                if attempt.label.startsWith "deep search" then 2
                else if attempt.label.startsWith "simp only ["
                     || attempt.label.startsWith "intros; rw ["
                     || attempt.label.startsWith "normalize (plumbing/cast); simp only [" then 1
                else 0
              let anteUsed := usesConstant postEnv ante proof
              let pp := toString (← Meta.ppExpr proof)
              let pp := if pp.length > 2000 then takeChars pp 2000 ++ " …[truncated]" else pp
              let usedConstants := proof.getUsedConstantsAsSet.toArray.map (·.toString)
              pure <| some <| Except.ok {
                closed := true
                script := attempt.label
                anteUsed
                auditComplete := true
                dualityFlagged
                dualityFlags
                kernelReplay := kr
                proof := pp
                usedConstants
                bridgeDepth
                : DirectionOutcome
              }
      pure r
    catch e =>
      if trace then
        IO.eprintln s!"[semanteq]     escaped IO error on `{takeChars attempt.label 80}`: {e}"
      failedScripts := failedScripts.push
        s!"{attempt.label} (escaped: {takeChars (toString e) 150})"
      escaped := true
      pure none
    if trace then
      let status := match outcome? with
        | some (Except.ok _) => "closed"
        | some (Except.error (true, _)) => "incomplete"
        | some (Except.error (false, _)) => "rejected"
        | none => "failed"
      IO.eprintln s!"[semanteq]     {(← IO.monoMsNow) - t0}ms {status}: {takeChars attempt.label 120}"
    match outcome? with
    | some (Except.ok o) => return { o with rejectedScripts, failedScripts, rejectedProofs }
    | some (Except.error (true, incReason)) =>
      return {
        closed := false
        auditComplete := false
        auditIncompleteReason := incReason
        rejectedScripts := rejectedScripts.push s!"audit-incomplete: {incReason}"
        failedScripts
        rejectedProofs
      }
    | some (Except.error (false, rejected)) =>
      match rejected.splitOn "\u0000" with
      | [reason, pp] =>
        rejectedScripts := rejectedScripts.push reason
        rejectedProofs := rejectedProofs.push pp
      | _ =>
        rejectedScripts := rejectedScripts.push rejected
        rejectedProofs := rejectedProofs.push ""
    | none => unless escaped do failedScripts := failedScripts.push attempt.label
  return { rejectedScripts, failedScripts, rejectedProofs }

/-- Prove the target statement `goalType` from the antecedent theorem `ante`. -/
def proveDirectionTiered (env0 fullEnv env : Environment) (opts : Options) (goalType : Expr)
    (ante : Name) (anteRawType : Expr) (anteLevelParams : List Name)
    (forbid : NameSet) (anteCanon : Expr) (goalIsCand : Bool)
    (poolCache : IO.Ref (Option (Array PoolEntry × Array PoolEntry × Array PoolEntry)))
    : IO DirectionOutcome := do
  let trace := (← getConfig).trace
  let recDepth : Nat := 512
  let searchOpts := (strictOptions opts).set `maxHeartbeats (← getConfig).searchHeartbeats |>.set `maxRecDepth recDepth
  let discoveryOpts := (strictOptions opts).set `maxHeartbeats (1000000 : Nat) |>.set `maxRecDepth recDepth
  let preSearchEnv := env.setExporting false
  let defeqTrue ← try
    runTermElabM env searchOpts do
      pure (← goalDefeqTrue goalType)
  catch _ => pure false
  if trace && defeqTrue then
    IO.eprintln s!"[semanteq]   probes: goalDefeqTrue={defeqTrue}"
  let script (s : String) : Attempt := ⟨s, tryScript goalType s⟩
  let mut phase1 : Array Attempt := #[
    script s!"intros; simp only [{ante}]",
    ⟨s!"structural solve_by_elim [{ante}, <structural>]", do
      let root ← Meta.mkFreshExprMVar goalType
      structuralClose ante root.mvarId!⟩,
    ⟨"normalize (plumbing/cast) + structural", do
      Meta.MetaM.run' (normalizeThenSolve goalType ante)⟩,
    ⟨s!"intros; apply (allowSynthFailures) {ante}; <structural close>", do
      Meta.MetaM.run' (applyDelayedInstance goalType ante)⟩
  ]
  phase1 := phase1.push
    ⟨"structure repackaging", do
      Meta.MetaM.run' (repackagingClose ante goalType (forbid := forbid))⟩
  phase1 := phase1.push
    ⟨"restricted exact?", do
      match ← Meta.MetaM.run' (restrictedSearch preSearchEnv goalType ante) with
      | some (proof, _) => pure (some proof)
      | none => pure none⟩
  let flags := fun (o : DirectionOutcome) => { o with goalDefeqTrue := defeqTrue }
  let gateCache ← IO.mkRef (none : Option GateResult)
  let harvestRef ← IO.mkRef (#[] : Array HarvestEntry)
  let depthRef ← IO.mkRef (0 : Nat)
  let nLemmaCap := (← getConfig).lemmaCap
  let nStateCap := (← getConfig).stateCap
  let preGate := !(← getConfig).noPregate
  let searchDepth := (← getConfig).depth
  let preGateVerdict : GateResult ← if !preGate then pure .pass else
    try
      runTermElabM env searchOpts do
        let v ← essentialUseAudit ante forbid anteCanon goalType (mkConst ante)
        gateCache.set (some v)
        pure v
    catch e => pure (.incomplete s!"pre-gate exception: {e}")
  let s ←
    match preGateVerdict with
    | .reject reason =>
      pure { rejectedScripts := #[s!"pre-gated: {reason}"] : DirectionOutcome }
    | .incomplete reason =>
      pure { auditComplete := false
             auditIncompleteReason := reason
             rejectedScripts := #[s!"pre-gated-incomplete: {reason}"]
             : DirectionOutcome }
    | .pass =>
    if defeqTrue then
      pure { rejectedScripts := #["gated: goal is definitionally \
        trivial (no relational evidence possible)"] : DirectionOutcome }
    else do
      let s1 ← proveGoal env0 fullEnv env searchOpts ante anteRawType anteLevelParams forbid anteCanon goalType phase1 gateCache
      if s1.closed || !s1.auditComplete then
        pure s1
      else do
        let t0 ← IO.monoMsNow
        let pools ← match ← poolCache.get with
          | some p => pure p
          | none =>
            let p ← try
              runTermElabM env discoveryOpts do
                let moduleRef ← Meta.Rewrites.createModuleTreeRef
                let refStmt  := if goalIsCand then anteCanon else goalType
                let candStmt := if goalIsCand then goalType else anteCanon
                let pr ← discoverHypBridges refStmt forbid "ref" moduleRef
                let pc ← discoverHypBridges candStmt forbid "cand" moduleRef
                let fillPerm (es : Array PoolEntry) : Term.TermElabM (Array PoolEntry) :=
                  withHeartbeats probeBudget false do
                    let mut out : Array PoolEntry := #[]
                    for i in [0:es.size] do
                      let some e := es[i]? | break
                      if i < 96 then
                        out := out.push { e with perm := ← permOfLemma e.lem e.symm }
                      else
                        out := out.push e
                    pure out
                let prF ← try fillPerm pr catch _ => pure pr
                let pcF ← try fillPerm pc catch _ => pure pc
                let pt ← try discoverTransport refStmt candStmt forbid moduleRef
                         catch _ => pure #[]
                pure (prF, pcF, pt)
            catch e =>
              if trace then
                IO.eprintln s!"[semanteq]   discovery escaped IO error: {e}"
              pure (#[], #[], #[])
            poolCache.set (some p)
            pure p
        let (poolR, poolC, poolT) := pools
        let goalPool := (if goalIsCand then poolC else poolR).map
          fun e => { e with origin := "b-g" }
        let antePool := (if goalIsCand then poolR else poolC).map
          fun e => { e with origin := "b-a" }
        let mut seenK : NameSet := {}
        let mut pairPool : Array PoolEntry := #[]
        for e in goalPool ++ antePool do
          unless seenK.contains e.key do
            seenK := seenK.insert e.key
            pairPool := pairPool.push e
        for e in poolT do
          for symm in [false, true] do
            let e' := { e with symm }
            unless seenK.contains e'.key do
              seenK := seenK.insert e'.key
              pairPool := pairPool.push e'
        let goalNames : NameSet := goalPool.foldl (fun s e => s.insert e.lem) {}
        let anteNames : NameSet := antePool.foldl (fun s e => s.insert e.lem) {}
        pairPool := pairPool.map fun e =>
          { e with bothSides := goalNames.contains e.lem && anteNames.contains e.lem }
        let pool : Array String :=
          pairPool.map fun e =>
            s!"{e.lem}|{if e.symm then "symm" else "fwd"}|{e.origin}|p{e.probe}|r{e.rank}{if e.rfl? then "|rfl" else ""}"
        if trace then
          IO.eprintln s!"[semanteq]   discovery: {(← IO.monoMsNow) - t0}ms, pair pool \
            {pairPool.size} (goal-side {(pairPool.filter (fun e => e.origin == "b-g")).size}, \
            rfl-bait {(pairPool.filter (fun e => e.rfl?)).size})"
        let mut phase2 : Array Attempt := #[]
        let usable := pairPool.filter fun e => !e.rfl?
        let rankedEntries := usable.qsort PoolEntry.rankLt
        let armB := (← getConfig).armBudget
        let cappedEntries := Id.run do
          let cap := armB / 2
          let perms := rankedEntries.filter (·.perm)
          let nonPerms := rankedEntries.filter (!·.perm)
          let bound := min cap rankedEntries.size
          let mut out : Array PoolEntry := #[]
          let mut i := 0
          let mut j := 0
          while out.size < bound do
            if out.size < bound then
              if let some e := nonPerms[j]? then out := out.push e
            if out.size < bound then
              if let some e := nonPerms[j+1]? then out := out.push e
            j := j + 2
            if out.size < bound then
              if let some e := perms[i]? then out := out.push e
            i := i + 1
          out
        if trace && rankedEntries.size > cappedEntries.size then
          IO.eprintln s!"[semanteq]   arm budget: {rankedEntries.size} pool entries \
            ranked, {rankedEntries.size - cappedEntries.size} dropped beyond {armB / 2}"
        let hv := if searchDepth ≥ 2 then some harvestRef else none
        let goalHasPropHyp ← try
            runTermElabM env searchOpts do
              Meta.forallTelescope goalType fun xs _ => do
                for x in xs do
                  let decl ← x.fvarId!.getDecl
                  if (← Meta.isProp decl.type) && decl.binderInfo != .instImplicit then
                    return true
                return false
          catch _ => pure true
        for e in cappedEntries do
          phase2 := phase2.push (simpArm goalType ante e (harvest? := hv))
          let staged := goalHasPropHyp && e.origin == "b-g" && e.probe == 0
          phase2 := phase2.push
            ⟨s!"intros; rw [{e.arrow}] at *; <structural close>",
              if staged then do
                match ← Meta.MetaM.run' (rwStar goalType ante e.lem e.symm (shallow := true)
                              (harvest? := hv) (proofOverride? := e.inst?)) with
                | some p => pure (some p)
                | none => Meta.MetaM.run' (rwStar goalType ante e.lem e.symm (harvest? := hv)
                              (proofOverride? := e.inst?))
              else
                Meta.MetaM.run' (rwStar goalType ante e.lem e.symm (harvest? := hv)
                  (proofOverride? := e.inst?))⟩
        unless cappedEntries.isEmpty do
          phase2 := phase2.push (normalizeArm goalType ante cappedEntries)
        if searchDepth ≥ 2 && !cappedEntries.isEmpty then
          let fullNonPerm := rankedEntries.filter fun e => !e.perm
          let step2List := ((fullNonPerm.filter fun e => e.bothSides)
            ++ (fullNonPerm.filter fun e => !e.bothSides)
            ++ rankedEntries.filter (fun e => e.perm)).map fun e => (e.lem, e.symm)
          phase2 := phase2.push
            ⟨s!"deep search (multi-depth ≤ {searchDepth})", do
              let harvest ← harvestRef.get
              let permSet : NameSet := rankedEntries.foldl
                (fun st e => if e.perm then st.insert e.lem else st) {}
              let harvest := (harvest.filter fun h => !permSet.contains h.lem)
                ++ (harvest.filter fun h => permSet.contains h.lem)
              if harvest.isEmpty then pure none
              else
                match ← Meta.MetaM.run' (deepSearchLoop goalType ante harvest
                    step2List nLemmaCap nStateCap (← getConfig).deepLevelBudget searchDepth) with
                | some (p, d) => depthRef.set d; pure (some p)
                | none => pure none⟩
        phase2 := phase2 ++ (pairPool.filter fun e => e.rfl? && e.origin == "b-g").map
          (fun e => script s!"intros; rw [{e.arrow}]")
        let s2 ← proveGoal env0 fullEnv env searchOpts ante anteRawType anteLevelParams forbid anteCanon goalType phase2 gateCache
        pure { s2 with rejectedScripts := s1.rejectedScripts ++ s2.rejectedScripts
                     , failedScripts   := s1.failedScripts ++ s2.failedScripts
                     , rejectedProofs  := s1.rejectedProofs ++ s2.rejectedProofs
                     , discovered      := pool }
  if s.closed then
    let s ← if s.script.startsWith "deep search" then
        pure { s with bridgeDepth := ← depthRef.get }
      else pure s
    return flags s
  return flags s

/-- Is `e` a `Prop`? Reduction-aware via `Meta.isProp`. -/
def isPropStatement (env : Environment) (opts : Options) (e : Expr) : IO Bool :=
  runMetaM env opts do
    Meta.isProp e

end SemantEq
