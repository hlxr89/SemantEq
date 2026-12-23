import Lean
import SemantEq.Config
import SemantEq.Logic

/-!
# Statement extraction and comparison

Extracts each side's target proposition (by explicit `refDecl`/`candDecl` when
supplied, otherwise by non-auxiliary statement resolution supporting `private`
and `module`/`public` declarations), validates proposition kind before
`ExactMatch`/`DefEq`, lifts closed `def : Prop` by extracting its definitional
value `φ` (rather than `info.type = Prop`), audits transitive statement axioms
(rejecting `sorryAx` and non-standard axioms), and compares unfolded
statements without collapsing distinct typeclass instance binders.
-/

namespace SemantEq
open Lean Elab

/-- Namespace wrapping every declaration of the reference side in the shared env. -/
def refNamespace : Name := `SemantEqRef

/-- Namespace wrapping every declaration of the candidate side in the shared env. -/
def candNamespace : Name := `SemantEqCand

/-- The cancel token of the pair in flight. -/
initialize deadlineTokRef : IO.Ref (Option IO.CancelToken) ← IO.mkRef none

/-- Run a `MetaM` action in a given environment, with `setExporting false` so
private and `module`-scoped local declarations remain visible to extraction,
comparison, and proof search. -/
def runMetaM (env : Environment) (opts : Options) (x : Meta.MetaM α) : IO α := do
  let env' := env.setExporting false
  let coreCtx : Core.Context := { fileName := "<semanteq>", fileMap := default,
                                  options := strictOptions opts,
                                  cancelTk? := ← deadlineTokRef.get }
  let (a, _, _) ← x.toIO coreCtx { env := env' }
  return a

/-- Canonicalize universe parameter names of an expression to `u_0, u_1, …`. -/
def canonExpr (levelParams : List Name) (e : Expr) : Expr :=
  e.instantiateLevelParams levelParams
    (levelParams.mapIdx fun i _ => mkLevelParam (Name.mkSimple s!"u_{i}"))

/-- A declaration's type with universe parameter names canonicalized to `u_0, u_1, …`. -/
def canonType (info : ConstantInfo) : Expr :=
  canonExpr info.levelParams info.type

/-- Erase everything the kernel ignores for term equality (binder names, binder
info, `mdata`), so that `==` on the results is alpha-equivalence. -/
partial def stripAnnotations : Expr → Expr
  | .forallE _ t b _ => .forallE .anonymous (stripAnnotations t) (stripAnnotations b) .default
  | .lam _ t b _     => .lam .anonymous (stripAnnotations t) (stripAnnotations b) .default
  | .letE _ t v b _  => .letE .anonymous (stripAnnotations t) (stripAnnotations v) (stripAnnotations b) false
  | .app f a         => .app (stripAnnotations f) (stripAnnotations a)
  | .mdata _ b       => stripAnnotations b
  | .proj s i b      => .proj s i (stripAnnotations b)
  | e                => e

/-- Does string `s` look like a compiler-generated `match_N` suffix? -/
def isMatchSuffix (s : String) : Bool :=
  let cs := s.toList
  cs.take 6 == "match_".toList &&
    let rest := cs.drop 6
    !rest.isEmpty && rest.all (·.isDigit)

/-- Compiler-generated auxiliary suffixes excluded from selectable statements. -/
def isAuxSuffix (s : String) : Bool :=
  isMatchSuffix s ||
  [ "casesOn", "recOn", "rec", "brecOn", "binductionOn", "below", "ibelow",
    "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx",
    "inj", "injEq", "sizeOf_spec", "eq_def", "eq_unfold",
    "mk", "toFun" ].contains s

/-- Is `n` an `@[ext]`-generated lemma on a structure (same declaration range as
its parent structure, suffixed `.ext` or `.ext_iff`)? -/
def isExtGenerated (env : Environment) (n : Name) : Bool :=
  let un := privateToUserName n
  match un with
  | .str p s =>
    if s == "ext" || s == "ext_iff" then
      let parentIsStruct :=
        (getStructureInfo? env n.getPrefix).isSome ||
        (getStructureInfo? env p).isSome
      if !parentIsStruct then false
      else
        match declRangeExt.find? env n, declRangeExt.find? env n.getPrefix <|> declRangeExt.find? env p with
        | some rn, some rp => rn.range.pos == rp.range.pos
        | _, _ => true
    else false
  | _ => false

/-- Is `n` a compiler-generated auxiliary that must not be selected as a user
statement (while preserving user-written `private` declarations)? -/
def isAuxDecl (env : Environment) (n : Name) : Bool :=
  if n.hasMacroScopes then true
  else
    let un := privateToUserName n
    if un.isInternalDetail then true
    else if isAuxRecursor env n then true
    else if isExtGenerated env n then true
    else match un with
      | .str _ s => isAuxSuffix s
      | _ => false

/-- The extracted target statement of one side. -/
structure ExtractedStatement where
  /-- Declaration name as the user wrote it (side namespace and `_private` stripped). -/
  name        : Name
  /-- Exact constant name in the environment (including namespace and `_private`). -/
  fullName    : Name
  /-- Original universe parameter names of the declaration. -/
  levelParams : List Name := []
  /-- Raw proposition expression before universe canonicalization:
  `ti.type` for theorems, `di.value` for closed `def : Prop`. -/
  rawType     : Expr := default
  /-- Proposition expression with universe parameters canonicalized to `u_0, u_1, …`. -/
  type        : Expr
  typePP      : String
  /-- True when lifted from a closed `def`/`abbrev` of type `Prop` (`whnf ty == .sort .zero`). -/
  isDefProp   : Bool := false
  /-- True iff verified to be a valid proposition (`thmInfo` with `Meta.isProp ti.type` or
  closed `def : Prop` with `whnf di.type == .sort .zero`). Checked before `ExactMatch`/`DefEq`. -/
  isPropValid : Bool := false
  /-- True if the selected declaration is a forbidden `axiom`. -/
  isAxiom     : Bool := false
  /-- Source position where the declaration starts in the isolated file. -/
  startPos    : Position := ⟨1, 0⟩

/-- Classify a `ConstantInfo` as a statement candidate:
* `.thmInfo ti`: valid iff `Meta.isProp ti.type`; statement expression is `ti.type`.
* `.defnInfo di`: valid closed `def : Prop` iff `(← Meta.whnf di.type) == .sort .zero`;
  statement expression is `di.value` (never `di.type`, which is just `Prop`).
* `.axiomInfo ai`: marked `isAxiom := true`, `isPropValid := false`.
* anything else: `isPropValid := false`. -/
private def buildExtracted (n : Name) (info : ConstantInfo) (pos : Position)
    (ns? : Option Name) : Meta.MetaM ExtractedStatement := do
  let name := match ns? with
    | some ns => stripSideNs ns n
    | none => privateToUserName n
  match info with
  | .thmInfo ti =>
    let propOk ← isPropSafe ti.type
    let rawType := ti.type
    let type := canonExpr ti.levelParams rawType
    let typePP := toString (← Meta.ppExpr rawType)
    return { name, fullName := n, levelParams := ti.levelParams, rawType, type, typePP,
             isDefProp := false, isPropValid := propOk, isAxiom := false, startPos := pos }
  | .defnInfo di =>
    let tyWhnf ← try Meta.whnf di.type catch _ => pure di.type
    let isClosedPropDef := tyWhnf == .sort .zero
    if isClosedPropDef then
      let rawType := di.value
      let type := canonExpr di.levelParams rawType
      let typePP := toString (← Meta.ppExpr rawType)
      return { name, fullName := n, levelParams := di.levelParams, rawType, type, typePP,
               isDefProp := true, isPropValid := true, isAxiom := false, startPos := pos }
    else
      let rawType := di.type
      let type := canonExpr di.levelParams rawType
      let typePP := toString (← Meta.ppExpr rawType)
      return { name, fullName := n, levelParams := di.levelParams, rawType, type, typePP,
               isDefProp := false, isPropValid := false, isAxiom := false, startPos := pos }
  | .axiomInfo ai =>
    let rawType := ai.type
    let type := canonExpr ai.levelParams rawType
    let typePP := toString (← Meta.ppExpr rawType)
    return { name, fullName := n, levelParams := ai.levelParams, rawType, type, typePP,
             isDefProp := false, isPropValid := false, isAxiom := true, startPos := pos }
  | _ =>
    let rawType := info.type
    let type := canonExpr info.levelParams rawType
    let typePP := toString (← Meta.ppExpr rawType)
    return { name, fullName := n, levelParams := info.levelParams, rawType, type, typePP,
             isDefProp := false, isPropValid := false, isAxiom := false, startPos := pos }

/-- Does constant `n` match requested user declaration name `targetStr` (under
optional side namespace `ns?`, handling `private` names)? -/
private def matchesExplicitDecl (ns? : Option Name) (n : Name) (targetStr : String) : Bool :=
  let un := privateToUserName n
  let stripped := match ns? with
    | some ns => stripSideNs ns n
    | none => un
  stripped.toString == targetStr ||
  un.toString == targetStr ||
  n.toString == targetStr

/-- Extract a side's target statement.
When `explicitDecl?` is provided, resolves that exact declaration (supporting
`private` and `public` declarations) without falling back to `lastStatement?`.
When omitted, resolves the latest non-auxiliary statement declaration (preferring
theorems, closed `def : Prop`, or `axiom`s over trailing helper `def`s), while
excluding `match_N`, `casesOn`, `recOn`, and `@[ext]` generated lemmas. -/
def extractStatement (env : Environment) (opts : Options := {})
    (ns? : Option Name := none) (explicitDecl? : Option String := none)
    : IO (Option ExtractedStatement) := do
  runMetaM env opts do
    match explicitDecl? with
    | some targetStr =>
      let mut found : Option (Name × ConstantInfo × Position) := none
      for (n, info) in env.constants.map₂.toList do
        if let some ns := ns? then
          unless inSideNs ns n do continue
        if matchesExplicitDecl ns? n targetStr then
          let pos := match ← findDeclarationRanges? n with
            | some r => r.range.pos
            | none => ⟨1, 0⟩
          found := some (n, info, pos)
          break
      match found with
      | none => return none
      | some (n, info, pos) => return some (← buildExtracted n info pos ns?)
    | none =>
      let mut bestStmt : Option (Name × ConstantInfo × Position) := none
      let mut bestAny  : Option (Name × ConstantInfo × Position) := none
      for (n, info) in env.constants.map₂.toList do
        if isAuxDecl env n then continue
        if let some ns := ns? then
          unless inSideNs ns n do continue
        let some ranges ← findDeclarationRanges? n | continue
        let pos := ranges.range.pos
        let laterThan (cur : Option (Name × ConstantInfo × Position)) : Bool :=
          match cur with
          | none => true
          | some (_, _, bp) => bp.line < pos.line || (bp.line == pos.line && bp.column < pos.column)
        if laterThan bestAny then
          bestAny := some (n, info, pos)
        let isStmtKind ← match info with
          | .thmInfo _ => pure true
          | .axiomInfo _ => pure true
          | .defnInfo di =>
            let wh ← try Meta.whnf di.type catch _ => pure di.type
            pure (wh == .sort .zero)
          | _ => pure false
        if isStmtKind && laterThan bestStmt then
          bestStmt := some (n, info, pos)
      match bestStmt <|> bestAny with
      | none => return none
      | some (n, info, pos) => return some (← buildExtracted n info pos ns?)

/-- Backward-compatible alias for `extractStatement` without an explicit name. -/
def lastStatement? (env : Environment) (opts : Options := {}) (ns? : Option Name := none)
    : IO (Option ExtractedStatement) :=
  extractStatement env opts ns? none

/-- Check transitive axioms of `stmt.rawType` in the post-target environment:
synthesizes a throwaway `def _se_stmt_ax_check : Prop := stmt.rawType` via
kernel `addDecl` and checks `collectAxioms ⊆ {propext, Quot.sound, Classical.choice}`.
Catches `sorryAx` in theorem types, sorried answer placeholders, sorried
`_proof_N` auxiliaries, sorried `def : Prop` values, local axioms, and native
compiler-trust axioms. -/
def checkStatementAxioms (env : Environment) (opts : Options) (stmt : ExtractedStatement)
    : IO (Option String) := do
  if stmt.rawType.hasSorry then
    return some s!"statement '{stmt.name}' contains sorryAx directly"
  try
    runMetaM env opts do
      let checkName := `_se_stmt_ax_check
      let decl := Declaration.defnDecl {
        name := checkName
        levelParams := stmt.levelParams
        type := .sort .zero
        value := stmt.rawType
        hints := .abbrev
        safety := .safe
      }
      Lean.addDecl decl
      let axs ← Lean.collectAxioms checkName
      for a in axs do
        unless isStdAxiom a do
          return some s!"statement '{stmt.name}' transitively depends on forbidden axiom '{a}'"
      return none
  catch e =>
    return some s!"statement axiom check failed for '{stmt.name}': {e}"

/-- Delta-unfold every side-local declaration (any constant under the given
namespaces, including `_private`-mangled ones) occurring in `e`, then beta-reduce.
Compiler-generated `_proof_N` auxiliaries are expanded via `allowOpaque := true`
(safe after `checkStatementAxioms` verifies no `sorryAx` in statements). -/
def unfoldLocalDefs (env : Environment) (opts : Options) (nss : List Name) (e : Expr)
    : IO Expr :=
  runMetaM env opts do
    let inAnyNs (n : Name) : Bool := nss.any (fun ns => inSideNs ns n)
    let mut e := e
    for _ in [0:8] do
      let e' ← Meta.deltaExpand e inAnyNs
      let e' ← Core.betaReduce e'
      let kenv := (← getEnv).toKernelEnv
      let e' ← Meta.transform e' (pre := fun sub => do
        match sub.getAppFn with
        | .const c us =>
          if inAnyNs c && (privateToUserName c).isInternalDetail then
            if let some info := kenv.find? c <|> (← getEnv).find? c then
              if let some v := info.value? (allowOpaque := true) then
                let v := v.instantiateLevelParams info.levelParams us
                return .visit ((mkAppN v sub.getAppArgs).headBeta)
          return .continue
        | _ => return .continue)
      if e' == e then
        return e
      e := e'
    return e

/-- Outcome of comparing the two extracted statements in the shared environment. -/
structure StatementComparison where
  alphaEq      : Bool
  defEq?       : Option Bool := none
  /-- Both statements after local-definition unfolding (what was actually compared). -/
  refUnfolded  : String := ""
  candUnfolded : String := ""
  /-- The unfolded statement `Expr`s, for the implication-search stage (not serialized). -/
  refExpr      : Expr := default
  candExpr     : Expr := default

instance : ToJson StatementComparison where
  toJson c := Json.mkObj
    [ ("alphaEq", Json.bool c.alphaEq)
    , ("defEq", match c.defEq? with | some b => Json.bool b | none => Json.null)
    , ("refUnfolded", Json.str c.refUnfolded)
    , ("candUnfolded", Json.str c.candUnfolded) ]

/-- Compare the two statement types in the shared environment: unfold
side-local definitions without collapsing distinct typeclass instance binders,
then check alpha-equality and definitional equality. -/
def compareStatements (env : Environment) (refT candT : Expr) (opts : Options := {})
    : IO StatementComparison := do
  let nss := [refNamespace, candNamespace]
  let refU ← unfoldLocalDefs env opts nss refT
  let candU ← unfoldLocalDefs env opts nss candT
  let refUnfolded := toString (← runMetaM env opts <| Meta.ppExpr refU)
  let candUnfolded := toString (← runMetaM env opts <| Meta.ppExpr candU)
  let alphaEq := stripAnnotations refU == stripAnnotations candU
  let base : StatementComparison :=
    { alphaEq, refUnfolded, candUnfolded, refExpr := refU, candExpr := candU }
  if alphaEq then
    return { base with defEq? := some true }
  try
    let defEq ← runMetaM env opts <| Meta.withNewMCtxDepth <| Meta.isDefEq refU candU
    return { base with defEq? := some defEq }
  catch _ =>
    return base

end SemantEq
