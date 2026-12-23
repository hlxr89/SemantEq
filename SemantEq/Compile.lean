import Lean
import SemantEq.Config
import SemantEq.Logic

/-!
# Compiling one side of a pair

`compileSide` runs the Lean frontend, header and commands, on one raw source
string in an exact, isolated base environment matching its imports, strict
options (`relaxedAutoImplicit = false`, `Elab.async = false`), and `module`
flag (`isModule`).

* `baseEnvCache` is keyed on exact ordered `(imports, options, isModule)` —
  subset-collapsing / `supersetEnv` reuse is disabled so narrow-import files
  cannot inherit names from previously cached environments.
* `module` / `public import` visibility is honored via `HeaderSyntax.isModule`,
  `HeaderSyntax.imports`, and `OLeanLevel.exported`.
* Forbidden option overrides (`set_option relaxedAutoImplicit true`,
  `set_option debug.skipKernelTC`) and `#exit` are rejected before elaboration.
-/

namespace SemantEq
open Lean Elab

/-- Compile report for one side (reference or candidate) of a pair. -/
structure SideReport where
  ok          : Bool := false
  errors      : Array String := #[]
  /-- Always `false`: superset environment reuse is disabled. -/
  supersetEnv : Bool := false
  isModule    : Bool := false
deriving Inhabited

/-- A compiled side: the report plus, when the frontend ran to completion, the
final command state for statement extraction and local-closure checking. -/
structure CompiledSide where
  report    : SideReport
  cmdState? : Option Command.State := none
  baseEnv?  : Option Environment := none

private unsafe def enableInitializersExecutionUnsafe : IO Unit :=
  Lean.enableInitializersExecution

@[implemented_by enableInitializersExecutionUnsafe]
def enableInitializersExecution : IO Unit := pure ()

/-- Render the error-severity messages of a log. -/
def renderErrors (log : MessageLog) : BaseIO (Array String) := do
  let mut errs := #[]
  for msg in log.toArray do
    if msg.severity matches .error then
      errs := errs.push (← msg.toString)
  return errs

/-- Exact cache key for an imported base environment:
ordered `(module, isExported, importAll, isMeta)` tuples + `(autoImplicit,
relaxedAutoImplicit)` + `isModule`. -/
structure BaseEnvKey where
  imports             : Array (Name × Bool × Bool × Bool)
  autoImplicit        : Bool
  relaxedAutoImplicit : Bool
  isModule            : Bool
  deriving BEq

/-- Deduplicate imports in order, merging module export/all/meta flags.
Prevents duplicate `Init` entries emitted by `HeaderSyntax.imports` from
causing redundant multi-GB imports. -/
def dedupImports (imports : Array Import) : Array Import := Id.run do
  let mut out : Array Import := #[]
  for i in imports do
    match out.findIdx? (·.module == i.module) with
    | some idx =>
      let prev := out[idx]!
      out := out.set! idx {
        prev with
        isExported := prev.isExported || i.isExported
        importAll := prev.importAll || i.importAll
        isMeta := prev.isMeta || i.isMeta
      }
    | none =>
      out := out.push i
  return out

def mkBaseEnvKey (imports : Array Import) (opts : Options) (isModule : Bool) : BaseEnvKey :=
  let impKey := (dedupImports imports).map fun i => (i.module, i.isExported, i.importAll, i.isMeta)
  { imports := impKey
    autoImplicit := opts.getBool `autoImplicit true
    relaxedAutoImplicit := opts.getBool `relaxedAutoImplicit false
    isModule }

/-- Process-wide exact cache of imported base environments (no subset collapsing). -/
initialize baseEnvCache : IO.Ref (Array (BaseEnvKey × Environment)) ←
  IO.mkRef #[]

/-- Exact cached `importModules`. Never reuses a superset environment. -/
def cachedImportModules (imports : Array Import) (opts : Options)
    (isModule : Bool := false) : IO (Environment × Bool) := do
  let opts := strictOptions opts
  let imports := dedupImports imports
  let key := mkBaseEnvKey imports opts isModule
  let entries ← baseEnvCache.get
  for (k, env) in entries do
    if k == key then
      return (env, false)
  let maxEnvs := (← getConfig).maxEnvs
  if maxEnvs > 0 && entries.size ≥ maxEnvs then
    throw <| IO.userError <|
      s!"refusing to build base environment #{entries.size + 1} for imports {imports.map (·.module)}: " ++
      "distinct import set cap exceeded. Run one worker process per import set or set SEMANTEQ_MAX_ENVS=0."
  IO.eprintln s!"[semanteq] importing (exact cache miss #{entries.size + 1}, isModule={isModule}): {imports.map (·.module)}"
  enableInitializersExecution
  let level := if isModule then OLeanLevel.exported else OLeanLevel.private
  let env ← importModules (leakEnv := true) (loadExts := true) (level := level)
    imports opts (trustLevel := 1024)
  baseEnvCache.modify (·.push (key, env))
  return (env, false)

/-- Inspect parsed command syntax for forbidden option overrides
(`set_option relaxedAutoImplicit true`, `set_option debug.skipKernelTC`, and
`set_option autoImplicit true` when `autoImplicit` is disabled) or `#exit`. -/
def checkForbiddenCommands (env : Environment) (opts : Options) (input : String)
    (startPos : String.Pos.Raw) : Option String := Id.run do
  let ictx := Parser.mkInputContext input "<directive-check>"
  let pmctx : Parser.ParserModuleContext := { env, options := opts }
  let mut pstate : Parser.ModuleParserState := { pos := startPos }
  let msgs : MessageLog := {}
  let autoImpDisabled := !(opts.getBool `autoImplicit true)
  repeat
    let prevPos := pstate.pos
    let (stx, pstate', msgs') := Parser.parseCommand ictx pmctx pstate msgs
    let k := stx.getKind
    if k == ``Parser.Command.exit then
      return some "forbidden command: #exit"
    if Parser.isTerminalCommand stx then break
    if msgs'.hasErrors then break
    pstate := pstate'
    let slice := (Substring.Raw.mk input prevPos pstate.pos).toString
    if let some optHit := stx.find? (fun s =>
        s.isOfKind ``Parser.Command.set_option || s.isOfKind ``Parser.Command.in) then
      let _ := optHit
      if (slice.splitOn "relaxedAutoImplicit").length > 1 && (slice.splitOn "true").length > 1 then
        return some "forbidden directive: set_option relaxedAutoImplicit true"
      if autoImpDisabled && (slice.splitOn "autoImplicit").length > 1 && (slice.splitOn "true").length > 1 then
        return some "forbidden directive: set_option autoImplicit true"
      if (slice.splitOn "skipKernelTC").length > 1 then
        return some "forbidden directive: set_option debug.skipKernelTC"
  return none

/-- Run the full Lean frontend on `input`, a self-contained Lean source with
its imports, against the exact cached environment of its header. -/
def compileSide (input : String) (fileName : String := "<input>") (opts : Options := {})
    : IO CompiledSide := do
  let opts := strictOptions opts
  let inputCtx := Parser.mkInputContext input fileName
  try
    let (headerStx, parserState, messages) ← Parser.parseHeader inputCtx
    if messages.hasErrors then
      return { report := { ok := false, errors := ← renderErrors messages } }
    let hdr : HeaderSyntax := ⟨headerStx⟩
    let isModule := hdr.isModule
    let imports := hdr.imports
    let (env, supersetEnv) ← cachedImportModules imports opts (isModule := isModule)
    if let some bad := checkForbiddenCommands env opts input parserState.pos then
      return { report := { ok := false, errors := #[bad], supersetEnv, isModule } }
    let cmdState := Command.mkState env messages opts
    let st ← IO.processCommands inputCtx parserState cmdState
    let errors ← renderErrors st.commandState.messages
    return { report := { ok := errors.isEmpty, errors, supersetEnv, isModule },
             cmdState? := some st.commandState,
             baseEnv? := some env }
  catch e =>
    return { report := { ok := false, errors := #[toString e] } }

end SemantEq
