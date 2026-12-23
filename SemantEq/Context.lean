import Lean
import SemantEq.Compile
import SemantEq.Statement
import SemantEq.ClosureCheck
import SemantEq.Config

/-!
# Per-pair environments

Builds clean branched environments over the union of both sides' imports:

```
env₀    = base (union imports)
          + reference preamble (under `SemantEqRef`)
          + candidate preamble (under `SemantEqCand`)
envA    = env₀ + reference statement (+ lifted ref thm if `def : Prop`)
envB    = env₀ + candidate statement (+ lifted cand thm if `def : Prop`)
envFull = envA + candidate statement
```

Hardening applied:
* Textual `normalizeCode`/`rootAnchorDecl` sharing, `tryPartialShare`, and
  `hoistLibraryNamespaces` are disabled so neither side can inject shared
  definitions, instances, or root-namespace declarations into the other.
* `normalizeCode` preserves string-literal whitespace and emits a space for
  block comments (`f/- -/x` → `f x`).
* `declaringPreamble` includes `"public "` and `"meta "`.
* Exact command spans via `Parser.parseCommand` isolate only the target
  declaration command (excluding trailing declarations).
* `module` / `public import` flags are preserved through `unionImports`.
* Namespace containment (`checkNamespaceContainment`) blocks `_root_.` escapes.
* Clean-base local-closure verification (`verifyLocalClosure`) runs on both
  sides across `envA`, `envB`, and `envFull`.
-/

namespace SemantEq
open Lean Elab

/-- Lifted antecedent theorem names for closed `def : Prop` targets. -/
def liftedRefName  : Name := refNamespace ++ `_se_lifted_ref
def liftedCandName : Name := candNamespace ++ `_se_lifted_cand

/-- One side split into its import header, module flag, and source text. -/
structure SideSource where
  imports   : Array Import
  isModule  : Bool := false
  body      : String
  input     : String
  headerEnd : String.Pos.Raw

/-- Parse a side's header without building an environment. -/
def parseSide (input : String) (fileName : String) : IO (Except (Array String) SideSource) := do
  let inputCtx := Parser.mkInputContext input fileName
  let (headerStx, parserState, messages) ← Parser.parseHeader inputCtx
  if messages.hasErrors then
    return .error (← renderErrors messages)
  let hdr : HeaderSyntax := ⟨headerStx⟩
  let headerEnd := parserState.pos
  let body := (Substring.Raw.mk input headerEnd input.rawEndPos).toString
  return .ok { imports := hdr.imports, isModule := hdr.isModule, body, input, headerEnd }

/-- Find the exact byte span `[cmdStart, cmdEnd]` of the top-level Lean command
containing `declStart`, using `Parser.parseCommand`. Excludes any trailing
commands after the target declaration. -/
def findCommandSpan (env : Environment) (opts : Options) (src : SideSource)
    (declStart : Position) : IO (Option (String.Pos.Raw × String.Pos.Raw)) := do
  try
    let ictx := Parser.mkInputContext src.input "<cmd-span>"
    let declByte := ictx.fileMap.ofPosition declStart
    let pmctx : Parser.ParserModuleContext := { env := env.setExporting false, options := strictOptions opts }
    let mut pstate : Parser.ModuleParserState := { pos := src.headerEnd }
    let msgs : MessageLog := {}
    let mut best : Option (String.Pos.Raw × String.Pos.Raw) := none
    repeat
      let prevPos := pstate.pos
      let (stx, pstate', msgs') := Parser.parseCommand ictx pmctx pstate msgs
      if Parser.isTerminalCommand stx then break
      if msgs'.hasErrors then break
      pstate := pstate'
      let cmdStart := prevPos
      let cmdEnd := pstate.pos
      if cmdStart ≤ declByte && declByte < cmdEnd then
        best := some (cmdStart, cmdEnd)
        break
    return best
  catch _ =>
    return none

/-- The side's preamble text from `headerEnd` up to `cmdStart`. -/
def SideSource.preambleBeforePos (src : SideSource) (cmdStart : String.Pos.Raw) : String :=
  (Substring.Raw.mk src.input src.headerEnd cmdStart).toString

/-- The side's target declaration text only (`[cmdStart, cmdEnd]`), excluding
trailing declarations after `cmdEnd`, padded with leading newlines to preserve
original line coordinates. -/
def SideSource.statementSpan (src : SideSource) (cmdStart cmdEnd : String.Pos.Raw) : String :=
  let fileMap := (Parser.mkInputContext src.input "<pos>").fileMap
  let startLine := (fileMap.toPosition cmdStart).line
  let text := (Substring.Raw.mk src.input cmdStart cmdEnd).toString
  String.join (List.replicate (startLine + 1) "\n") ++ text

/-- Fallback when exact command span parsing fails. -/
def SideSource.preambleBefore (src : SideSource) (declStart : Position) : String :=
  let fileMap := (Parser.mkInputContext src.input "<pos>").fileMap
  let declPos := fileMap.ofPosition declStart
  (Substring.Raw.mk src.input src.headerEnd declPos).toString

def SideSource.statementFrom (src : SideSource) (declStart : Position) : String :=
  let fileMap := (Parser.mkInputContext src.input "<pos>").fileMap
  let declPos := fileMap.ofPosition declStart
  let text := (Substring.Raw.mk src.input declPos src.input.rawEndPos).toString
  String.join (List.replicate (declStart.line + 1) "\n") ++ text

/-- Union of both sides' imports, preserving module export/all/meta flags. -/
def unionImports (a b : Array Import) : Array Import := Id.run do
  let mut imports : Array Import := #[]
  for i in a ++ b do
    match imports.findIdx? (·.module == i.module) with
    | some idx =>
      let prev := imports[idx]!
      imports := imports.set! idx {
        prev with
        isExported := prev.isExported || i.isExported
        importAll := prev.importAll || i.importAll
        isMeta := prev.isMeta || i.isMeta
      }
    | none =>
      imports := imports.push i
  return imports

/-- Build the base environment for a pair from the union import set and module flag. -/
def mkBaseEnv (imports : Array Import) (opts : Options := {}) (isModule : Bool := false)
    : IO (Except (Array String) Environment) := do
  try
    return .ok (← cachedImportModules imports opts (isModule := isModule)).1
  catch e =>
    return .error #[toString e]

/-- Error payload of a failed `buildBranchedContext`. -/
structure SharedContext where
  importErrors : Array String := #[]
  refErrors    : Array String := #[]
  candErrors   : Array String := #[]

/-- Comment stripper for `normalizeCode`: preserves string literals verbatim and
replaces `/- ... -/` block comments with `' '` so adjacent tokens never fuse. -/
private partial def stripCommentsAux : List Char → Nat → Bool → List Char
  | [], _, _ => []
  | '\\' :: d :: tl, 0, true => '\\' :: d :: stripCommentsAux tl 0 true
  | '"' :: tl, 0, true => '"' :: stripCommentsAux tl 0 false
  | c :: tl, 0, true => c :: stripCommentsAux tl 0 true
  | '/' :: '-' :: tl, d, false => stripCommentsAux tl (d + 1) false
  | '-' :: '/' :: tl, 1, false => ' ' :: stripCommentsAux tl 0 false
  | '-' :: '/' :: tl, d + 1, false => stripCommentsAux tl d false
  | _ :: tl, d + 1, false => stripCommentsAux tl (d + 1) false
  | '-' :: '-' :: tl, 0, false => ' ' :: stripCommentsAux (tl.dropWhile (· != '\n')) 0 false
  | '"' :: tl, 0, false => '"' :: stripCommentsAux tl 0 true
  | c :: tl, 0, false => c :: stripCommentsAux tl 0 false
  | c :: tl, d + 1, true => c :: stripCommentsAux tl (d + 1) true

/-- Normalized code representation with string-literal whitespace and
block-comment token boundaries preserved. -/
def normalizeCode (s : String) : String := Id.run do
  let stripped := stripCommentsAux s.toList 0 false
  let mut out := ""
  let mut pendingWs := false
  let mut inStr := false
  let mut escaped := false
  for c in stripped do
    if inStr then
      out := out.push c
      if escaped then
        escaped := false
      else if c == '\\' then
        escaped := true
      else if c == '"' then
        inStr := false
    else if c == '"' then
      if pendingWs && !out.isEmpty then out := out.push ' '
      pendingWs := false
      inStr := true
      out := out.push c
    else if c.isWhitespace then
      pendingWs := true
    else
      if pendingWs && !out.isEmpty then out := out.push ' '
      pendingWs := false
      out := out.push c
  return out

/-- Does a preamble declare constants? Includes `public ` and `meta `. -/
def declaringPreamble (pre : String) : Bool :=
  (pre.splitOn "\n").any fun l =>
    let l := l.trimAscii.copy
    [ "def ", "structure ", "inductive ", "class ", "abbrev ", "instance",
      "theorem ", "lemma ", "opaque ", "axiom ", "noncomputable ", "private ",
      "protected ", "public ", "meta ", "@[", "mutual" ].any (·.isPrefixOf l)

/-- Elaborate `source` from an explicit command state under strict options. -/
def elabResume (state : Command.State) (source : String) (fileName : String)
    : IO (Except (Array String) Command.State) := do
  let inputCtx := Parser.mkInputContext source fileName
  let (_, parserState, messages) ← Parser.parseHeader inputCtx
  if messages.hasErrors then
    return .error (← renderErrors messages)
  let st ← IO.processCommands inputCtx parserState { state with messages := messages }
  let errors ← renderErrors st.commandState.messages
  if errors.isEmpty then
    return .ok st.commandState
  return .error errors

/-- Add a lifted theorem declaration `theorem <name>.{levelParams} : <propExpr> := sorryAx <propExpr> false`
into `env` via kernel `addDecl`, so closed `def : Prop` targets participate in
implication search identically to theorem declarations. -/
def addLiftedTheorem (env : Environment) (opts : Options) (name : Name)
    (levelParams : List Name) (propExpr : Expr) : IO (Except String Environment) := do
  try
    let env' ← runMetaM env opts do
      let val := mkApp2 (mkConst ``sorryAx [.zero]) propExpr (mkConst ``Bool.false)
      let decl := Declaration.thmDecl {
        name, levelParams, type := propExpr, value := val
      }
      Lean.addDecl decl
      getEnv
    return .ok env'
  catch e =>
    return .error (toString e)

/-- The branched environments of a pair. -/
structure BranchedContext where
  /-- Clean pre-statement environment (`base` + `refPre` + `candPre`, without
  `refStmt` and without `candStmt`) used for kernel `addDecl` verification. -/
  env0?        : Option Environment := none
  /-- Proving environment for `ref → cand`: `env0` + `refStmt` (+ lifted ref if `def : Prop`). -/
  envA?        : Option Environment := none
  /-- Proving environment for `cand → ref`: `env0` + `candStmt` (+ lifted cand if `def : Prop`). -/
  envB?        : Option Environment := none
  /-- Comparison environment: `envA` + `candStmt`. -/
  envFull?     : Option Environment := none
  /-- Effective antecedent theorem name in `envA` (`liftedRefName` for `def : Prop`). -/
  refAnteName  : Name := .anonymous
  /-- Effective antecedent theorem name in `envB` (`liftedCandName` for `def : Prop`). -/
  candAnteName : Name := .anonymous
  importErrors : Array String := #[]
  refErrors    : Array String := #[]
  candErrors   : Array String := #[]

/-- Build the branched environments of a pair without textual, partial, or
root-hoisted preamble sharing, with exact command spans, namespace containment
checks, and clean-base local-closure verification on both sides. -/
def buildBranchedContext (refSrc candSrc : SideSource)
    (refIsoEnv candIsoEnv : Environment)
    (refIso candIso : ExtractedStatement)
    (opts : Options := {})
    : IO BranchedContext := do
  let opts := strictOptions opts
  let anyModule := refSrc.isModule || candSrc.isModule
  match ← mkBaseEnv (unionImports refSrc.imports candSrc.imports) opts (isModule := anyModule) with
  | .error es => return { importErrors := es }
  | .ok base =>
  -- Exact command spans exclude any trailing declarations after the target
  let (refPre, refStmtSrc) ← match ← findCommandSpan refIsoEnv opts refSrc refIso.startPos with
    | some (s, e) => pure (refSrc.preambleBeforePos s, refSrc.statementSpan s e)
    | none => pure (refSrc.preambleBefore refIso.startPos, refSrc.statementFrom refIso.startPos)
  let (candPre, candStmtSrc) ← match ← findCommandSpan candIsoEnv opts candSrc candIso.startPos with
    | some (s, e) => pure (candSrc.preambleBeforePos s, candSrc.statementSpan s e)
    | none => pure (candSrc.preambleBefore candIso.startPos, candSrc.statementFrom candIso.startPos)
  -- Elaborate ref preamble under `SemantEqRef`
  let sBase := Command.mkState base {} opts
  match ← elabResume sBase s!"namespace {refNamespace}\n{refPre}" "<branch.ref.preamble>" with
  | .error es => return { refErrors := es }
  | .ok sRefPre =>
  if let some esc := checkNamespaceContainment base sRefPre.env refNamespace then
    return { refErrors := #[esc] }
  -- Elaborate cand preamble under `SemantEqCand` (fresh command state; no sharing)
  let sMid := Command.mkState sRefPre.env {} opts
  match ← elabResume sMid s!"namespace {candNamespace}\n{candPre}" "<branch.cand.preamble>" with
  | .error es => return { candErrors := es }
  | .ok sCandPre =>
  if let some esc := checkNamespaceContainment sRefPre.env sCandPre.env candNamespace then
    return { candErrors := #[esc] }
  let env0 := sCandPre.env
  -- envB: candidate statement over env0
  match ← elabResume sCandPre candStmtSrc "<branch.cand.stmt>" with
  | .error es => return { candErrors := es }
  | .ok sB =>
  if let some esc := checkNamespaceContainment env0 sB.env candNamespace then
    return { candErrors := #[esc] }
  -- envA: reference statement over env0 (resuming ref preamble scopes)
  match ← elabResume { sRefPre with env := env0 } refStmtSrc "<branch.ref.stmt>" with
  | .error es => return { refErrors := es }
  | .ok sA =>
  if let some esc := checkNamespaceContainment env0 sA.env refNamespace then
    return { refErrors := #[esc] }
  -- envFull: candidate statement over envA
  match ← elabResume { sCandPre with env := sA.env } candStmtSrc "<branch.full>" with
  | .error es => return { candErrors := es }
  | .ok sFull =>
  if let some esc := checkNamespaceContainment sA.env sFull.env candNamespace then
    return { candErrors := #[esc] }
  -- Resolve the exact target declarations by their known isolated names
  let refNameStr := refIso.name.toString
  let candNameStr := candIso.name.toString
  let some refInA ← extractStatement sA.env opts (ns? := refNamespace) (explicitDecl? := some refNameStr)
    | return { refErrors := #[s!"reference target '{refNameStr}' missing in merged envA"] }
  let some candInB ← extractStatement sB.env opts (ns? := candNamespace) (explicitDecl? := some candNameStr)
    | return { candErrors := #[s!"candidate target '{candNameStr}' missing in merged envB"] }
  let some refInFull ← extractStatement sFull.env opts (ns? := refNamespace) (explicitDecl? := some refNameStr)
    | return { refErrors := #[s!"reference target '{refNameStr}' missing in merged envFull"] }
  let some candInFull ← extractStatement sFull.env opts (ns? := candNamespace) (explicitDecl? := some candNameStr)
    | return { candErrors := #[s!"candidate target '{candNameStr}' missing in merged envFull"] }
  -- Verify full clean-base local-closure equivalence on both sides across all branches
  if let some err ← verifyLocalClosure refIsoEnv sA.env opts refNamespace refIso refInA then
    return { refErrors := #[s!"local-closure drift (ref/envA): {err}"] }
  if let some err ← verifyLocalClosure refIsoEnv sFull.env opts refNamespace refIso refInFull then
    return { refErrors := #[s!"local-closure drift (ref/envFull): {err}"] }
  if let some err ← verifyLocalClosure candIsoEnv sB.env opts candNamespace candIso candInB then
    return { candErrors := #[s!"local-closure drift (cand/envB): {err}"] }
  if let some err ← verifyLocalClosure candIsoEnv sFull.env opts candNamespace candIso candInFull then
    return { candErrors := #[s!"local-closure drift (cand/envFull): {err}"] }
  -- Lift closed `def : Prop` targets to antecedent theorems in envA / envB
  let (envA, refAnteName) ← if refInA.isDefProp then
      match ← addLiftedTheorem sA.env opts liftedRefName refInA.levelParams refInA.rawType with
      | .ok e => pure (e, liftedRefName)
      | .error err => return { refErrors := #[s!"failed to lift ref def:Prop: {err}"] }
    else
      pure (sA.env, refInA.fullName)
  let (envB, candAnteName) ← if candInB.isDefProp then
      match ← addLiftedTheorem sB.env opts liftedCandName candInB.levelParams candInB.rawType with
      | .ok e => pure (e, liftedCandName)
      | .error err => return { candErrors := #[s!"failed to lift cand def:Prop: {err}"] }
    else
      pure (sB.env, candInB.fullName)
  return {
    env0? := some env0
    envA? := some envA
    envB? := some envB
    envFull? := some sFull.env
    refAnteName
    candAnteName
  }

end SemantEq
