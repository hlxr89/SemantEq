import SemantEq.Compile
import SemantEq.Statement
import SemantEq.ClosureCheck
import SemantEq.Context
import SemantEq.Search
import SemantEq.Config

/-!
# Batch driver

Input: JSONL, one pair per line:

  {"id": "...", "reference": "<raw lean source>", "candidate": "<raw lean source>",
   "ref_decl": "<optional>", "cand_decl": "<optional>"}

Per pair:

1. both sides are compiled in isolated exact-import environments under strict
   options (`relaxedAutoImplicit = false`, `Elab.async = false`), rejecting
   forbidden directives and validating proposition kind and transitive statement
   axioms before any equivalence comparison;
2. branched environments are built over the union of both sides' imports without
   cross-side preamble sharing, verifying namespace containment and clean-base
   local-closure equality across all branches;
3. statements past `ExactMatch`/`DefEq` get the bidirectional implication search,
   with kernel `env0.addDecl` verification of every accepted direction (including
   `ExactMatch`/`DefEq`), verified kernel-only auxiliary transplanting (no
   `Declaration.axiomDecl` injection), fail-closed gate auditing, and
   involution-duality detection.
-/

namespace SemantEq
open Lean

/-- One input pair, both sides as raw Lean source text plus optional explicit decl names. -/
structure PairInput where
  id        : String
  reference : String
  candidate : String
  refDecl   : Option String := none
  candDecl  : Option String := none

/-- Parse one JSONL line into a pair. Supports optional `"ref_decl"` / `"refDecl"`
and `"cand_decl"` / `"candDecl"`. -/
def parsePairLine (line : String) : Except String PairInput := do
  let j ← Json.parse line
  let id ← j.getObjValAs? String "id"
  let reference ← j.getObjValAs? String "reference"
  let candidate ← j.getObjValAs? String "candidate"
  let optStr (k1 k2 : String) : Option String :=
    (j.getObjValAs? String k1).toOption <|> (j.getObjValAs? String k2).toOption
  return {
    id, reference, candidate
    refDecl := optStr "ref_decl" "refDecl"
    candDecl := optStr "cand_decl" "candDecl"
  }

/-- The compile-stage verdict; `none` when both sides compile. -/
def compileVerdict? (ref cand : SideReport) : Option String :=
  match ref.ok, cand.ok with
  | true,  true  => none
  | false, true  => some "ReferenceCompileError"
  | true,  false => some "CandidateCompileError"
  | false, false => some "BothCompileError"

/-- The verdict from the two direction outcomes (failing closed on incomplete
audits and flagging involution dualities separately). -/
def implicationVerdict (refToCand candToRef : DirectionOutcome) : String :=
  if !refToCand.auditComplete || !candToRef.auditComplete then
    "CheckerError"
  else
    match refToCand.closed, candToRef.closed with
    | true,  true  =>
      if refToCand.dualityFlagged || candToRef.dualityFlagged then
        "DualityFlagged"
      else if !refToCand.kernelReplay.verified || !candToRef.kernelReplay.verified then
        "CheckerError"
      else
        "EquivalentRestricted"
    | true,  false => "LikelyTooWeak"
    | false, true  => "LikelyTooStrong"
    | false, false => "Inconclusive"

/-- The `reference` or `candidate` object of a record. -/
def sideJson (r : SideReport) (stmt? : Option ExtractedStatement) : Json :=
  Json.mkObj <|
    [ ("ok", Json.bool r.ok)
    , ("errors", Json.arr (r.errors.map Json.str))
    , ("supersetEnv", Json.bool r.supersetEnv)
    , ("isModule", Json.bool r.isModule) ]
    ++ match stmt? with
       | some s => [("statement", Json.mkObj
           [ ("name", Json.str s.name.toString)
           , ("type", Json.str s.typePP)
           , ("isDefProp", Json.bool s.isDefProp)
           , ("isPropValid", Json.bool s.isPropValid)
           , ("levelParams", Json.arr (s.levelParams.toArray.map (Json.str ·.toString))) ])]
       | none => []

/-- The `context` object of a `ContextMergeError` record. -/
def contextJson (ctx : SharedContext) : Json :=
  Json.mkObj
    [ ("importErrors", Json.arr (ctx.importErrors.map Json.str))
    , ("refErrors", Json.arr (ctx.refErrors.map Json.str))
    , ("candErrors", Json.arr (ctx.candErrors.map Json.str)) ]

/-- Constants used by `e` that are missing from `env`. -/
def missingConstants (env : Environment) (e : Expr) : Array Name :=
  e.getUsedConstants.filter (fun c => !env.contains c)

/-- Safe replacement for axiom-injecting auxiliary repair:
never injects `Declaration.axiomDecl`. Only transplants compiler-internal
auxiliaries (`match_N`, `_proof_N`) from `shared` via real kernel `Lean.addDecl`
using their actual `.defnDecl` / `.thmDecl` values, after verifying
`collectAxioms c ⊆ {propext, Quot.sound, Classical.choice}` and that `c` does
not reference any constant in `forbidden`. -/
partial def transplantVerifiedAuxes (shared env : Environment) (forbidden : NameSet)
    (e : Expr) (fuel : Nat := 8) : IO Environment := do
  if fuel == 0 then return env
  let missing := missingConstants env e
  if missing.isEmpty then return env
  let mut env := env
  for c in missing do
    if env.contains c || forbidden.contains c then continue
    unless (privateToUserName c).isInternalDetail do continue
    let some info := shared.toKernelEnv.find? c <|> shared.find? c | continue
    let axOk ← try
      runMetaM shared {} do
        let axs ← Lean.collectAxioms c
        return axs.all isStdAxiom
    catch _ => pure false
    unless axOk do continue
    let depExprs : Array Expr := match info.value? (allowOpaque := true) with
      | some v => #[info.type, v]
      | none => #[info.type]
    let touchesForbid := depExprs.any fun de =>
      de.getUsedConstants.any forbidden.contains
    if touchesForbid then continue
    for de in depExprs do
      env ← transplantVerifiedAuxes shared env forbidden de (fuel - 1)
    let decl? : Option Declaration := match info with
      | .defnInfo di => some (Declaration.defnDecl {
          name := di.name, levelParams := di.levelParams, type := di.type,
          value := di.value, hints := di.hints, safety := di.safety })
      | .thmInfo ti => some (Declaration.thmDecl {
          name := ti.name, levelParams := ti.levelParams, type := ti.type,
          value := ti.value })
      | _ => none
    if let some decl := decl? then
      try
        env ← runMetaM env {} do
          Lean.addDecl decl
          getEnv
      catch _ => pure ()
  return env

/-- A direction search under an optional wall-clock limit (default disabled: `--timeout 0`). -/
def underDeadline (tok : IO.CancelToken) (x : IO DirectionOutcome) : IO DirectionOutcome := do
  if ← tok.isSet then return {}
  try x catch e => if ← tok.isSet then return {} else throw e

/-- The environments and statements of a pair once both sides compiled, passed
proposition & statement-axiom checks, and passed local-closure checks. -/
structure PairEnvs where
  env0         : Environment
  envA         : Environment
  envB         : Environment
  env          : Environment
  refAnteName  : Name
  candAnteName : Name
  refSrc       : SideSource
  candSrc      : SideSource
  refIso       : ExtractedStatement
  candIso      : ExtractedStatement
  refStmt      : ExtractedStatement
  candStmt     : ExtractedStatement
  cmp          : StatementComparison

/-- How far a pair got before the direction searches. -/
inductive PairStage
  | compileFailed (verdict : String)
  | mergeFailed (ctx : SharedContext)
  | noStatement (verdict : String) (refStmt? candStmt? : Option ExtractedStatement)
  | invalidStatement (verdict : String) (reason : String) (refStmt? candStmt? : Option ExtractedStatement)
  | ready (envs : PairEnvs)

/-- The two compiled sides and how far the pair got. -/
structure PairPrep where
  ref   : CompiledSide
  cand  : CompiledSide
  stage : PairStage

/-- Compile both sides, validate proposition kind & transitive statement axioms
before merging/comparison, build clean branched environments with local-closure
verification, and compare statements. -/
def preparePair (p : PairInput) : IO PairPrep := do
  let opts := strictOptions
  let ref ← compileSide p.reference s!"<{p.id}.reference>" opts
  let cand ← compileSide p.candidate s!"<{p.id}.candidate>" opts
  let stage ← do
    match compileVerdict? ref.report cand.report, ref.cmdState?, cand.cmdState? with
    | some v, _, _ => pure (PairStage.compileFailed v)
    | none, some refSt, some candSt =>
      let refSrcE ← parseSide p.reference s!"<{p.id}.reference>"
      let candSrcE ← parseSide p.candidate s!"<{p.id}.candidate>"
      match refSrcE, candSrcE with
      | .ok refSrc, .ok candSrc =>
        let refIso? ← extractStatement refSt.env opts (ns? := none) (explicitDecl? := p.refDecl)
        let candIso? ← extractStatement candSt.env opts (ns? := none) (explicitDecl? := p.candDecl)
        match refIso?, candIso? with
        | none, _ => pure (.noStatement "ReferenceNoStatement" refIso? candIso?)
        | _, none => pure (.noStatement "CandidateNoStatement" refIso? candIso?)
        | some refIso, some candIso =>
          if refIso.isAxiom || candIso.isAxiom then
            pure (.invalidStatement "ForbiddenAxiom"
              s!"axiom statement forbidden (refAxiom={refIso.isAxiom}, candAxiom={candIso.isAxiom})"
              (some refIso) (some candIso))
          else if !refIso.isPropValid || !candIso.isPropValid then
            pure (.invalidStatement "NotAProposition"
              s!"non-Prop target rejected before comparison (refProp={refIso.isPropValid}, candProp={candIso.isPropValid})"
              (some refIso) (some candIso))
          else
            match ← checkStatementAxioms refSt.env opts refIso with
            | some axErr =>
              pure (.invalidStatement "StatementHasForbiddenAxiom" axErr (some refIso) (some candIso))
            | none =>
            match ← checkStatementAxioms candSt.env opts candIso with
            | some axErr =>
              pure (.invalidStatement "StatementHasForbiddenAxiom" axErr (some refIso) (some candIso))
            | none =>
              let ctx ← buildBranchedContext refSrc candSrc refSt.env candSt.env refIso candIso opts
              match ctx.env0?, ctx.envA?, ctx.envB?, ctx.envFull? with
              | some env0, some envA, some envB, some env =>
                let refStmt? ← extractStatement env opts (ns? := refNamespace)
                  (explicitDecl? := some refIso.name.toString)
                let candStmt? ← extractStatement env opts (ns? := candNamespace)
                  (explicitDecl? := some candIso.name.toString)
                match refStmt?, candStmt? with
                | none, _ => pure (.noStatement "ReferenceNoStatement" refStmt? candStmt?)
                | _, none => pure (.noStatement "CandidateNoStatement" refStmt? candStmt?)
                | some refStmt, some candStmt =>
                  let cmp ← compareStatements env refStmt.type candStmt.type opts
                  pure (.ready {
                    env0, envA, envB, env
                    refAnteName := ctx.refAnteName
                    candAnteName := ctx.candAnteName
                    refSrc, candSrc, refIso, candIso, refStmt, candStmt, cmp
                  })
              | _, _, _, _ =>
                pure (.mergeFailed {
                  importErrors := ctx.importErrors
                  refErrors := ctx.refErrors
                  candErrors := ctx.candErrors
                })
      | .error es, _ | _, .error es => pure (.mergeFailed { importErrors := es })
    | none, _, _ => pure (.compileFailed "InternalError")
  return { ref, cand, stage }

/-- Judge one pair and return its JSON record. -/
def processPair (p : PairInput) : IO Json := do
  let tPair ← IO.monoMsNow
  let limitSecs := (← getConfig).timeoutSecs
  let deadlineTok ← IO.CancelToken.new
  if limitSecs > 0 then
    deadlineTokRef.set (some deadlineTok)
    let _ ← IO.asTask (prio := .dedicated) do
      IO.sleep (limitSecs * 1000).toUInt32
      deadlineTok.set
  else
    deadlineTokRef.set none
  PackMemo.resetPair
  let prep ← preparePair p
  let mut refStmt? : Option ExtractedStatement := none
  let mut candStmt? : Option ExtractedStatement := none
  let mut cmp? : Option StatementComparison := none
  let mut dirs? : Option (DirectionOutcome × DirectionOutcome) := none
  let mut defEqKernel? : Option (KernelReplayResult × KernelReplayResult) := none
  let mut ctxErr? : Option SharedContext := none
  let mut errors : Array String := #[]
  let mut verdict : String := ""
  let mut auditComplete : Bool := true
  let mut kernelVerified : Bool := false
  let mut dualityFlagged : Bool := false
  let mut dualityDetails : Array String := #[]
  let opts := strictOptions
  match prep.stage with
  | .compileFailed v =>
    verdict := v
    auditComplete := false
  | .mergeFailed ctx =>
    verdict := "ContextMergeError"
    ctxErr? := some ctx
    auditComplete := false
  | .noStatement v r c =>
    verdict := v
    refStmt? := r
    candStmt? := c
    auditComplete := false
  | .invalidStatement v reason r c =>
    verdict := v
    refStmt? := r
    candStmt? := c
    errors := errors.push reason
  | .ready envs =>
    refStmt? := some envs.refStmt
    candStmt? := some envs.candStmt
    let cmp := envs.cmp
    cmp? := some cmp
    let refProp ← isPropStatement envs.env opts cmp.refExpr
    let candProp ← isPropStatement envs.env opts cmp.candExpr
    if !refProp || !candProp then
      verdict := "NotAProposition"
      errors := errors.push "statement expression failed Meta.isProp guard"
    else if cmp.alphaEq || cmp.defEq? == some true then
      let det := if cmp.alphaEq then "ExactMatch" else "DefEq"
      let (kr1, kr2) ← verifyDefEqKernel envs.env0 envs.env opts cmp.refExpr cmp.candExpr
      defEqKernel? := some (kr1, kr2)
      if kr1.verified && kr2.verified then
        verdict := det
        kernelVerified := true
      else
        verdict := "CheckerError"
        auditComplete := false
        errors := errors.push s!"kernel defEq replay failed: rtc={kr1.error}; ctr={kr2.error}"
    else
      let sideNames : NameSet :=
        ({} : NameSet)
          |>.insert envs.refStmt.fullName
          |>.insert envs.candStmt.fullName
          |>.insert envs.refAnteName
          |>.insert envs.candAnteName
      let envA ← transplantVerifiedAuxes envs.env envs.envA sideNames cmp.candExpr
      let envB ← transplantVerifiedAuxes envs.env envs.envB sideNames cmp.refExpr
      let missA := missingConstants envA cmp.candExpr
      let missB := missingConstants envB cmp.refExpr
      if !missA.isEmpty || !missB.isEmpty then
        verdict := "InternalError"
        auditComplete := false
        errors := errors.push s!"goal constants missing from proving env: {missA ++ missB}"
      else
        let poolCache ← IO.mkRef
          (none : Option (Array PoolEntry × Array PoolEntry × Array PoolEntry))
        let tRtc ← IO.monoMsNow
        let refToCand ← underDeadline deadlineTok <|
          proveDirectionTiered envs.env0 envs.env envA opts cmp.candExpr
            envs.refAnteName envs.refStmt.rawType envs.refStmt.levelParams
            sideNames cmp.refExpr (goalIsCand := true) poolCache
        let refToCand := { refToCand with elapsedMs := (← IO.monoMsNow) - tRtc }
        let tCtr ← IO.monoMsNow
        let candToRef ← underDeadline deadlineTok <|
          proveDirectionTiered envs.env0 envs.env envB opts cmp.refExpr
            envs.candAnteName envs.candStmt.rawType envs.candStmt.levelParams
            sideNames cmp.candExpr (goalIsCand := false) poolCache
        let candToRef := { candToRef with elapsedMs := (← IO.monoMsNow) - tCtr }
        dirs? := some (refToCand, candToRef)
        auditComplete := refToCand.auditComplete && candToRef.auditComplete
        dualityFlagged := refToCand.dualityFlagged || candToRef.dualityFlagged
        dualityDetails := refToCand.dualityFlags ++ candToRef.dualityFlags
        kernelVerified := refToCand.closed && candToRef.closed
          && refToCand.kernelReplay.verified && candToRef.kernelReplay.verified
        verdict := implicationVerdict refToCand candToRef
  if limitSecs > 0 && (← deadlineTok.isSet)
      && !(["ExactMatch", "DefEq", "EquivalentRestricted"].contains verdict) then
    verdict := "Timeout"
    auditComplete := false
  deadlineTokRef.set none
  let kernelReplayJson? : Option Json :=
    match defEqKernel? with
    | some (k1, k2) => some <| Json.mkObj [("ref_to_cand", toJson k1), ("cand_to_ref", toJson k2)]
    | none =>
      match dirs? with
      | some (rtc, ctr) => some <| Json.mkObj
          [("ref_to_cand", toJson rtc.kernelReplay), ("cand_to_ref", toJson ctr.kernelReplay)]
      | none => none
  return Json.mkObj <|
    [ ("id", Json.str p.id)
    , ("verdict", Json.str verdict)
    , ("kernelVerified", Json.bool kernelVerified)
    , ("auditComplete", Json.bool auditComplete)
    , ("dualityFlagged", Json.bool dualityFlagged)
    , ("dualityDetails", Json.arr (dualityDetails.map Json.str))
    , ("elapsedMs", Lean.ToJson.toJson ((← IO.monoMsNow) - tPair))
    , ("reference", sideJson prep.ref.report refStmt?)
    , ("candidate", sideJson prep.cand.report candStmt?) ]
    ++ (match cmp? with | some cmp => [("comparison", toJson cmp)] | none => [])
    ++ (match dirs? with
        | some (rtc, ctr) => [("directions", Json.mkObj
            [("ref_to_cand", toJson rtc), ("cand_to_ref", toJson ctr)])]
        | none => [])
    ++ (match kernelReplayJson? with | some kr => [("kernelReplay", kr)] | none => [])
    ++ (match ctxErr? with | some c => [("context", contextJson c)] | none => [])
    ++ (if errors.isEmpty then [] else [("errors", Json.arr (errors.map Json.str))])

/-- `processPair` behind the last-resort barrier. -/
def guardedPair (p : PairInput) : IO Json := do
  try
    processPair p
  catch e =>
    pure <| Json.mkObj
      [ ("id", Json.str p.id)
      , ("verdict", Json.str "InternalError")
      , ("kernelVerified", Json.bool false)
      , ("auditComplete", Json.bool false)
      , ("errors", Json.arr #[Json.str s!"uncaught exception: {e}"]) ]

def malformedResult (lineNo : Nat) (err : String) : Json :=
  Json.mkObj
    [ ("id", Json.str s!"<line {lineNo}>")
    , ("verdict", Json.str "MalformedInput")
    , ("error", Json.str err) ]

/-- Current resident set size in MB, read from `/proc/self/status` (Linux only). -/
def rssMB : IO (Option Nat) := do
  try
    let status ← IO.FS.readFile "/proc/self/status"
    for line in status.splitOn "\n" do
      if line.startsWith "VmRSS" then
        if let some kb := (String.ofList (line.toList.filter (·.isDigit))).toNat? then
          return some (kb / 1024)
    return none
  catch _ =>
    return none

/-- Human-readable rendering of one pair record. -/
def renderPair (j : Json) : String := Id.run do
  let str (o : Json) (k : String) : String := (o.getObjValAs? String k).toOption.getD ""
  let mut out := s!"── {str j "id"}\n   verdict: {str j "verdict"}"
  if let .ok ms := j.getObjValAs? Nat "elapsedMs" then out := out ++ s!"   ({ms} ms)"
  out := out ++ "\n"
  if (j.getObjValAs? Bool "dualityFlagged").toOption.getD false then
    if let .ok ds := j.getObjValAs? (Array String) "dualityDetails" then
      for d in ds do out := out ++ s!"   duality: {d}\n"
  for side in ["reference", "candidate"] do
    if let .ok sj := j.getObjVal? side then
      if let .ok errs := sj.getObjValAs? (Array String) "errors" then
        if !errs.isEmpty then
          out := out ++ s!"   {side} errors:\n"
          for e in errs do out := out ++ s!"      {e}\n"
  if let .ok errs := j.getObjValAs? (Array String) "errors" then
    for e in errs do out := out ++ s!"   error: {e}\n"
  if let .ok e := j.getObjValAs? String "error" then out := out ++ s!"   error: {e}\n"
  let indent (s : String) : String := String.intercalate "\n              " (s.splitOn "\n")
  match j.getObjVal? "directions" with
  | .ok dirs =>
    for (k, label) in [("ref_to_cand", "ref ⇒ cand"), ("cand_to_ref", "cand ⇒ ref")] do
      if let .ok d := dirs.getObjVal? k then
        if (d.getObjValAs? Bool "closed").toOption.getD false then
          out := out ++ s!"   {label}: proved\n      script: {str d "script"}\n      proof:  {indent (str d "proof")}\n"
        else
          let arr (k : String) : Array String := (d.getObjValAs? (Array String) k).toOption.getD #[]
          let rejected := arr "rejectedScripts"
          let failed := arr "failedScripts"
          let ms := (d.getObjValAs? Nat "elapsedMs").toOption.getD 0
          let timedOut := str j "verdict" == "Timeout"
          let why :=
            if let some r := rejected.back? then
              s!"last refusal ({rejected.size} proof{if rejected.size == 1 then "" else "s"} refused): {takeChars r 220}"
            else if timedOut && ms == 0 then "not attempted, the time limit had passed"
            else if timedOut then s!"stopped by the time limit after {failed.size} attempts without a proof"
            else if failed.isEmpty then "no attempt produced a proof"
            else s!"no proof found in {failed.size} attempts"
          out := out ++ s!"   {label}: not proved\n      {why}\n"
  | .error _ =>
    let v := str j "verdict"
    if v == "ExactMatch" || v == "DefEq" then
      out := out ++ "   identical statements, kernel-verified\n"
  return out

/-- Human-readable rendering of the `_meta` stamp. -/
def renderMeta (stamp : Json) : String :=
  match stamp.getObjVal? "_meta" with
  | .ok m =>
    let g (k : String) : String := (m.getObjValAs? String k).toOption.getD "?"
    let dirty := (m.getObjValAs? Bool "dirty").toOption.getD false
    s!"{g "tool"} {g "version"}  git {g "git"}{if dirty then " (dirty)" else ""}  {g "date"}"
  | .error _ => stamp.compress

/-- Process a JSONL file of pairs without superset warm-up caching. -/
def runBatch (inFile : System.FilePath) (emit : Json → IO Unit) : IO (Array Json) := do
  let trace := (← getConfig).trace
  let lines ← IO.FS.lines inFile
  let mut parsed : Array (Nat × Except String PairInput) := #[]
  let mut lineNo := 0
  for line in lines do
    lineNo := lineNo + 1
    unless line.trimAscii.isEmpty do
      parsed := parsed.push (lineNo, parsePairLine line)
  let mut results := #[]
  for (ln, r) in parsed do
    let result ← match r with
      | .error e => pure (malformedResult ln e)
      | .ok p => do
        let mem := match ← rssMB with
          | some mb => if trace then s!" (rss {mb} MB)" else ""
          | none => ""
        IO.eprintln s!"[semanteq] processing {p.id}{mem}"
        guardedPair p
    emit result
    results := results.push result
  return results

end SemantEq
