import Lean
import SemantEq.Logic
import SemantEq.Statement

/-!
# Clean-base local-closure verification and namespace containment

Verifies that elaborating a side inside the merged environment produced the
exact same mathematical statement and transitive helper closure as elaborating
that side independently on its clean import base, modulo a bijective local
constant map strictly confined to that side's namespace:

* Handles benign namespace prefixing (e.g. `Helper` ↔ `SemantEqCand.Helper`)
  and benign local `Decidable` instances, comparing compiler `_proof_N` Prop
  auxiliaries by type only.
* Rejects cross-side instance/notation hijacking (e.g. shadowed `LT ℕ` or
  `Add ℕ` inside helper bodies), mutated helper bodies, swapped structure
  fields, local `axiom`/`opaque` declarations, and `_root_.` namespace escapes.
-/

namespace SemantEq
open Lean Meta

/-- Assert that every declaration added to `after.constants.map₂` relative to
`before.constants.map₂` belongs strictly to `sideNs` (`inSideNs sideNs c`).
Blocks `_root_.` escapes and unmatched `end` escapes. -/
def checkNamespaceContainment (before after : Environment) (sideNs : Name) : Option String := Id.run do
  for (c, _) in after.constants.map₂.toList do
    if !before.constants.map₂.contains c then
      unless inSideNs sideNs c do
        return some s!"namespace escape: declaration '{c}' landed outside '{sideNs}'"
  return none

private structure ClosureState where
  isoToMerged : NameMap Name := {}
  mergedToIso : NameMap Name := {}
  verified    : NameSet := {}

private abbrev ClosureM := StateRefT ClosureState (ExceptT String IO)

private def failClosure (msg : String) : ClosureM Unit :=
  throw msg

private def findKernelInfo (env : Environment) (c : Name) : Option ConstantInfo :=
  env.toKernelEnv.find? c <|> env.find? c

private def isPropInEnv (env : Environment) (opts : Options) (ty : Expr) : IO Bool := do
  try
    runMetaM env opts (isPropSafe ty)
  catch _ => pure false

mutual

private partial def checkExprEq (isoEnv mergedEnv : Environment) (opts : Options)
    (sideNs : Name) (e1 e2 : Expr) : ClosureM Unit := do
  let e1 := e1.consumeMData
  let e2 := e2.consumeMData
  match e1, e2 with
  | .bvar i, .bvar j =>
    unless i == j do failClosure s!"bvar mismatch: #{i} vs #{j}"
  | .fvar f1, .fvar f2 =>
    unless f1 == f2 do failClosure "fvar mismatch"
  | .sort l1, .sort l2 =>
    unless l1 == l2 do failClosure s!"sort level mismatch: {l1} vs {l2}"
  | .lit l1, .lit l2 =>
    unless l1 == l2 do failClosure "literal mismatch"
  | .app f1 a1, .app f2 a2 =>
    checkExprEq isoEnv mergedEnv opts sideNs f1 f2
    checkExprEq isoEnv mergedEnv opts sideNs a1 a2
  | .forallE _ t1 b1 _, .forallE _ t2 b2 _ =>
    checkExprEq isoEnv mergedEnv opts sideNs t1 t2
    checkExprEq isoEnv mergedEnv opts sideNs b1 b2
  | .lam _ t1 b1 _, .lam _ t2 b2 _ =>
    checkExprEq isoEnv mergedEnv opts sideNs t1 t2
    checkExprEq isoEnv mergedEnv opts sideNs b1 b2
  | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ =>
    checkExprEq isoEnv mergedEnv opts sideNs t1 t2
    checkExprEq isoEnv mergedEnv opts sideNs v1 v2
    checkExprEq isoEnv mergedEnv opts sideNs b1 b2
  | .proj s1 i1 b1, .proj s2 i2 b2 =>
    unless i1 == i2 do failClosure s!"proj index mismatch: {i1} vs {i2}"
    checkConstPair isoEnv mergedEnv opts sideNs s1 s2
    checkExprEq isoEnv mergedEnv opts sideNs b1 b2
  | .const c1 us1, .const c2 us2 =>
    unless us1 == us2 do
      failClosure s!"universe argument mismatch on '{c1}' vs '{c2}': {us1} vs {us2}"
    checkConstPair isoEnv mergedEnv opts sideNs c1 c2
  | _, _ =>
    failClosure "expression constructor mismatch between isolated and merged elaboration"

private partial def checkConstPair (isoEnv mergedEnv : Environment) (opts : Options)
    (sideNs : Name) (c1 c2 : Name) : ClosureM Unit := do
  let loc1 := isLocalConst isoEnv c1
  let loc2 := isLocalConst mergedEnv c2
  if !loc1 && !loc2 then
    unless c1 == c2 do
      failClosure s!"imported constant drift: isolated '{c1}' vs merged '{c2}'"
    return
  if loc1 != loc2 then
    failClosure s!"local/imported constant drift (possible instance shadowing): isolated '{c1}' (local={loc1}) vs merged '{c2}' (local={loc2})"
  -- Both local: user-declared constants must live strictly inside `sideNs`.
  -- Compiler-generated internal auxiliaries (`_proof_N`, `match_N`) may be
  -- content-hash-deduplicated by Lean 4 across `envFull`, so they may resolve
  -- to an identically structured internal auxiliary anywhere in `mergedEnv`
  -- (their types/bodies/universes are still fully verified below).
  let isCompilerAux (c : Name) : Bool :=
    let un := privateToUserName c
    un.isInternalDetail || match un with | .str _ s => isMatchSuffix s | _ => false
  unless inSideNs sideNs c2 || (isCompilerAux c1 && isCompilerAux c2) do
    failClosure s!"cross-side constant leak: isolated '{c1}' resolved to '{c2}' outside '{sideNs}'"
  let st ← get
  if let some prev2 := st.isoToMerged.find? c1 then
    unless prev2 == c2 do
      failClosure s!"non-bijective local mapping: '{c1}' mapped to both '{prev2}' and '{c2}'"
  if let some prev1 := st.mergedToIso.find? c2 then
    unless prev1 == c1 do
      failClosure s!"non-bijective local mapping: '{c2}' mapped from both '{prev1}' and '{c1}'"
  if st.verified.contains c1 then
    return
  modify fun s => {
    isoToMerged := s.isoToMerged.insert c1 c2
    mergedToIso := s.mergedToIso.insert c2 c1
    verified := s.verified.insert c1
  }
  let some ci1 := findKernelInfo isoEnv c1
    | failClosure s!"isolated local constant '{c1}' missing from kernel env"
  let some ci2 := findKernelInfo mergedEnv c2
    | failClosure s!"merged local constant '{c2}' missing from kernel env"
  unless ci1.levelParams.length == ci2.levelParams.length do
    failClosure s!"universe parameter count mismatch on '{c1}' vs '{c2}'"
  let t1 := canonExpr ci1.levelParams ci1.type
  let t2 := canonExpr ci2.levelParams ci2.type
  checkExprEq isoEnv mergedEnv opts sideNs t1 t2
  let isInternalProof1 := (privateToUserName c1).isInternalDetail
  match ci1, ci2 with
  | .axiomInfo _, _ | _, .axiomInfo _ =>
    failClosure s!"forbidden local axiom '{c1}' / '{c2}' in statement closure"
  | .opaqueInfo _, _ | _, .opaqueInfo _ =>
    failClosure s!"forbidden local opaque constant '{c1}' / '{c2}' in statement closure"
  | .thmInfo _, .thmInfo _ =>
    -- Theorems are Prop-valued (proof-irrelevant); types already matched and
    -- axioms are audited separately by `checkStatementAxioms` and `auditProof`.
    return
  | .defnInfo d1, .defnInfo d2 =>
    unless d1.safety == d2.safety do
      failClosure s!"definition safety mismatch on '{c1}' vs '{c2}'"
    -- Compiler `_proof_N` Prop auxiliaries are compared by type only.
    let tyIsProp ← liftM (m := IO) (isPropInEnv isoEnv opts d1.type)
    if isInternalProof1 && tyIsProp then
      return
    let v1 := canonExpr d1.levelParams d1.value
    let v2 := canonExpr d2.levelParams d2.value
    checkExprEq isoEnv mergedEnv opts sideNs v1 v2
  | .inductInfo i1, .inductInfo i2 =>
    unless i1.numParams == i2.numParams && i1.numIndices == i2.numIndices
        && i1.isRec == i2.isRec && i1.isUnsafe == i2.isUnsafe
        && i1.ctors.length == i2.ctors.length do
      failClosure s!"inductive header mismatch on '{c1}' vs '{c2}'"
    -- Verify structure field names and exact order match (blocks swapped fields)
    match getStructureInfo? isoEnv c1, getStructureInfo? mergedEnv c2 with
    | some si1, some si2 =>
      unless si1.fieldNames == si2.fieldNames do
        failClosure s!"structure field mismatch on '{c1}' vs '{c2}': {si1.fieldNames} vs {si2.fieldNames}"
    | none, none => pure ()
    | _, _ => failClosure s!"structure metadata mismatch on '{c1}' vs '{c2}'"
    for (ctor1, ctor2) in i1.ctors.zip i2.ctors do
      checkConstPair isoEnv mergedEnv opts sideNs ctor1 ctor2
  | .ctorInfo k1, .ctorInfo k2 =>
    unless k1.cidx == k2.cidx && k1.numParams == k2.numParams && k1.numFields == k2.numFields do
      failClosure s!"constructor layout mismatch on '{c1}' vs '{c2}'"
    checkConstPair isoEnv mergedEnv opts sideNs k1.induct k2.induct
  | .recInfo r1, .recInfo r2 =>
    unless r1.numParams == r2.numParams && r1.numIndices == r2.numIndices
        && r1.numMotives == r2.numMotives && r1.numMinors == r2.numMinors
        && r1.rules.length == r2.rules.length do
      failClosure s!"recursor layout mismatch on '{c1}' vs '{c2}'"
    for (ru1, ru2) in r1.rules.zip r2.rules do
      unless ru1.nfields == ru2.nfields do
        failClosure s!"recursor rule field count mismatch on '{c1}' vs '{c2}'"
      checkConstPair isoEnv mergedEnv opts sideNs ru1.ctor ru2.ctor
      let rhs1 := canonExpr r1.levelParams ru1.rhs
      let rhs2 := canonExpr r2.levelParams ru2.rhs
      checkExprEq isoEnv mergedEnv opts sideNs rhs1 rhs2
  | _, _ =>
    failClosure s!"constant kind mismatch on '{c1}' vs '{c2}'"

end

/-- Verify that `mergedStmt` in `mergedEnv` has the exact same statement
expression and full transitive local closure as `isoStmt` in `isoEnv` under a
bijective local-name map restricted to `sideNs`.
Returns `none` on success, or `some errMsg` on any divergence. -/
def verifyLocalClosure (isoEnv mergedEnv : Environment) (opts : Options)
    (sideNs : Name) (isoStmt mergedStmt : ExtractedStatement) : IO (Option String) := do
  let isoE := isoEnv.setExporting false
  let mergedE := mergedEnv.setExporting false
  if isoStmt.levelParams.length != mergedStmt.levelParams.length then
    return some s!"statement universe parameter count drifted for '{isoStmt.name}': {isoStmt.levelParams.length} vs {mergedStmt.levelParams.length}"
  let e1 := canonExpr isoStmt.levelParams isoStmt.rawType
  let e2 := canonExpr mergedStmt.levelParams mergedStmt.rawType
  let act : ClosureM Unit := checkExprEq isoE mergedE opts sideNs e1 e2
  match ← (act.run {}).run with
  | .ok _ => return none
  | .error msg => return some msg

end SemantEq
