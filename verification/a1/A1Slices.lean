/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
Adapted in part from the project's Replay.lean and Exchange.lean.
See NOTICE for the prior versions of the replay tool.

The A1 reader follows the private proof bodies of split modules, processes
input files in reverse import order, and preserves the selected declarations
without changing their types or values. See the accompanying verification notes.
-/
import Lean
open Lean System
set_option autoImplicit false

namespace A1Slices

abbrev Table := Std.HashMap Name ConstantInfo

def ordinaryAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
def quotNames : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]
def banned : List Name :=
  [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw <| IO.userError msg

def log (msg : String) : IO Unit := do
  IO.println msg
  (← IO.getStdout).flush

def lookup (tab : Table) (n : Name) : IO ConstantInfo := do
  let some c := tab[n]? | throw <| IO.userError s!"Missing declaration {n}"
  return c

def theoremInfo (tab : Table) (n : Name) : IO TheoremVal := do
  let .thmInfo t ← lookup tab n | throw <| IO.userError s!"Expected a theorem {n}"
  ensure t.levelParams.isEmpty s!"Unexpected universe parameters for {n}"
  return t

def propInfo (tab : Table) (n : Name) : IO DefinitionVal := do
  let .defnInfo d ← lookup tab n | throw <| IO.userError s!"Expected a definition {n}"
  ensure (d.levelParams.isEmpty && d.type.isProp) s!"Expected a monomorphic Prop {n}"
  return d

-- The standard BEq Expr uses alpha equivalence. It does not require equal binder names.
deriving instance BEq for Lean.QuotKind

def same (a b : ConstantInfo) : Bool := Id.run do
  match a, b with
  | .axiomInfo x, .axiomInfo y => return x == y
  | .defnInfo x, .defnInfo y => return x == y
  | .thmInfo x, .thmInfo y => return x == y
  | .opaqueInfo x, .opaqueInfo y => return x == y
  | .quotInfo x, .quotInfo y => return x.toConstantVal == y.toConstantVal && x.kind == y.kind
  | .inductInfo x, .inductInfo y =>
    return x.toConstantVal == y.toConstantVal && x.all == y.all &&
      x.numParams == y.numParams && x.numIndices == y.numIndices &&
      x.ctors == y.ctors && x.numNested == y.numNested && x.isRec == y.isRec &&
      x.isUnsafe == y.isUnsafe && x.isReflexive == y.isReflexive
  | .ctorInfo x, .ctorInfo y => return x == y
  | .recInfo x, .recInfo y => return x == y
  | _, _ => return false

def detail (a b : ConstantInfo) : String := Id.run do
  if a.levelParams != b.levelParams then return "universe parameters"
  if a.type != b.type then return "type"
  if a.all != b.all then return "mutual block"
  if a.value? true != b.value? true then
    if a.isTheorem && b.isTheorem then return "theorem proof"
    return "definition, opaque body or declaration kind"
  return "declaration kind, reducibility hints or metadata"

def checkKind (ci : ConstantInfo) : IO Unit := do
  if ci.isPartial || ci.isUnsafe then
    throw <| IO.userError s!"Partial or unsafe declaration {ci.name}"
  if ci.isAxiom && !ordinaryAxioms.contains ci.name then
    throw <| IO.userError s!"Unexpected axiom {ci.name}"
  if banned.contains ci.name then throw <| IO.userError s!"Disallowed constant {ci.name}"

def checkPrimitives (tab : Table) : IO Unit := do
  -- Read exactly the toolchain files that introduce these primitives. Do not
  -- let an unrelated Init root on LEAN_PATH stand in for the installed one.
  let base := (← Lean.findSysroot) / "lib" / "lean" / "Init"
  let mut found : List Name := []
  let required := ordinaryAxioms ++ quotNames
  for part in ["Prelude", "Core"] do
    let file := base / (part ++ ".olean")
    let ds ← Lean.readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]
    let some (data, _) := ds[2]? | throw <| IO.userError s!"Missing toolchain data {file}"
    for trusted in data.constants do
      let n := trusted.name
      if !required.contains n then continue
      ensure (!found.contains n) s!"Duplicate Init primitive {n}"
      let ci ← lookup tab n
      ensure (same trusted ci) s!"Nonstandard Init primitive {n}"
      found := n :: found
  ensure (found.length == required.length) "Missing standard Init primitives"
  log "Matched the three axioms and four quotient primitives against Init."

def checkClosed (tab : Table) : IO Unit := do
  let mut count := 0
  for (n, ci) in tab do
    checkKind ci
    if ci.isTheorem then count := count + 1
    for dep in ci.getUsedConstantsAsSet do
      if !tab.contains dep then
        throw <| IO.userError s!"Missing dependency {dep} from {n}"
    if let .inductInfo iv := ci then
      for i in iv.all do
        let some (.inductInfo w) := tab[i]? |
          throw <| IO.userError s!"Missing mutual inductive {i} from {n}"
        ensure (w.all == iv.all) s!"Inconsistent mutual inductive group for {n}"
      for c in iv.ctors do
        let some (.ctorInfo k) := tab[c]? |
          throw <| IO.userError s!"Missing constructor {c} from {n}"
        ensure (k.induct == n) s!"Incorrect inductive for {c}"
  checkPrimitives tab
  log s!"Checked {tab.size} declarations including {count} theorems."

def readEntries (data : ModuleData) : IO Table := do
  ensure (data.constants.size == data.constNames.size) "Bad parallel constant arrays"
  let mut tab : Table := {}
  for ci in data.constants, n in data.constNames do
    if ci.name != n || tab.contains n then
      throw <| IO.userError s!"Repeated or inconsistent constant name {n}"
    tab := tab.insert n ci
  return tab

def readPlain (file : System.FilePath) : IO Table := do
  let (data, _) ← Lean.readModuleData file
  ensure (!data.isModule && data.imports.isEmpty &&
          data.extraConstNames.isEmpty && data.entries.isEmpty)
    s!"Expected a standalone proof object at {file}"
  let tab ← readEntries data
  log s!"Read {tab.size} declarations from {file}."
  return tab

def save (file : System.FilePath) (mod : Name) (tab : Table) : IO Unit := do
  if ← file.pathExists then throw <| IO.userError s!"Refusing to overwrite {file}"
  let constants := tab.toArray.map Prod.snd
  Lean.saveModuleData file mod
    {isModule := false, imports := #[], constNames := constants.map (·.name),
     constants, extraConstNames := #[], entries := #[]}
  log s!"Saved {tab.size} declarations with no imports in {file}."

def replay (tab : Table) : IO Unit := do
  log s!"Starting fresh kernel replay of {tab.size} declarations."
  let kernel ← (← Lean.mkEmptyEnvironment).toKernelEnv.replay tab
  for (n, ci) in tab do
    let some got := kernel.find? n | throw <| IO.userError s!"Not replayed {n}"
    if !same ci got then throw <| IO.userError s!"Replayed {n} differs in {detail ci got}"
  let mut more := 0
  for (n, ci) in kernel.constants do
    if !tab.contains n then
      let .recInfo r := ci | throw <| IO.userError s!"Unexpected generated declaration {n}"
      ensure (!r.isUnsafe && r.all.all tab.contains) s!"Bad generated recursor {n}"
      more := more + 1
  log s!"Replayed all types and bodies. The kernel supplied {more} additional recursors."

def peel (ty : Expr) (expected : Name) : IO Expr := do
  let .forallE _ dom tail _ := ty |
    throw <| IO.userError s!"Missing hypothesis {expected}"
  ensure (dom == mkConst expected && !tail.hasLooseBVars)
    s!"Expected a nondependent hypothesis {expected}"
  return tail


def application := `EffectiveBSD.congruent_of_mod8_of_lower
def conclusion := `EffectiveBSD.congruent_of_mod8
def lower := `OAI.NumberTheory.BSD.Lower
def lowerProof := `OAI.NumberTheory.BSD.rankLowerBound

abbrev Names := Std.HashSet Name

/-- Resolve the actual transitive header graph in topological order. -/
partial def visit (out : IO.FS.Handle) (n : Name) (seen : Names) (stack : NameSet) :
    IO Names := do
  if seen.contains n then return seen
  ensure (!stack.contains n) s!"Cycle at {n}"
  let f ← Lean.findOLean n
  let (data, _) ← readModuleData f
  let mut seen := seen
  let mut deps := #[]
  for imp in data.imports do
    seen ← visit out imp.module seen (stack.insert n)
    deps := deps.push imp.module.toString
  let layout := if data.isModule then "split" else "single"
  out.putStrLn s!"{n}\t{layout}\t{f}\t{String.intercalate "," deps.toList}"
  return seen.insert n

def graph (file : FilePath) (mods : List String) : IO Unit := do
  let out ← IO.FS.Handle.mk file .write
  let mut seen := ({} : Names)
  for mod in mods do
    seen ← visit out mod.toName seen {}
    out.flush
    log s!"{mod} cumulative module count {seen.size}"

def readNames (file : FilePath) : IO Names := do
  let (data, _) ← readModuleData file
  ensure (data.constants.isEmpty && data.constNames.isEmpty && data.entries.isEmpty &&
          data.imports.isEmpty && !data.isModule) s!"Invalid name inventory {file}"
  return Std.HashSet.ofArray data.extraConstNames

def saveNames (file : FilePath) (ns : Names) : IO Unit := do
  ensure (!(← file.pathExists)) s!"Existing name inventory {file}"
  Lean.saveModuleData file `A1PendingNames
    { isModule := false, imports := #[], constNames := #[], constants := #[],
      extraConstNames := ns.toArray, entries := #[] }

def lines (file : FilePath) : IO (Array String) := do
  return (← IO.FS.lines file).map (·.trimAscii.toString) |>.filter (!·.isEmpty)

def loadData (file : FilePath) (layout : String) : IO ModuleData := do
  match layout with
  | "single" =>
    let (data, _) ← readModuleData file
    ensure (!data.isModule) s!"Expected a legacy module {file}"
    return data
  | "split" =>
    let ds ← readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]
    let some (data, _) := ds[2]? | throw <| IO.userError s!"Missing private part {file}"
    ensure data.isModule s!"Expected a split module {file}"
    return data
  | _ => throw <| IO.userError s!"Unknown layout {layout}"

/-- Select reachable declarations. Only the set of outstanding names passes
between ranges of the dependency graph. A declaration, once selected, cannot
depend on a file later in the topological order. The final check tests consistency
of duplicate equation theorems and closure, independently of the intermediate inventories. -/
def selectRange (listPath previous output : FilePath) (seeds : List String) : IO Unit := do
  let mut needed : Names ← if previous.toString == "-" then
    pure (Std.HashSet.ofList (seeds.map String.toName))
    else readNames previous
  let mut result : Table := {}
  let mut count := 0
  let logFile ← IO.FS.Handle.mk (output.withExtension "provenance") .write
  for line in ← lines listPath do
    let mod :: layout :: file :: _ := line.splitOn "\t" | throw <| IO.userError "Bad module list"
    let data ← loadData (FilePath.mk file) layout
    count := count + 1
    let roots := data.constNames.filter needed.contains
    if roots.isEmpty then continue
    let table ← readEntries data
    let mut todo := roots.toList
    let before := result.size
    repeat
      let n :: tail := todo | break
      todo := tail
      if result.contains n then continue
      let some ci := table[n]? | throw <| IO.userError s!"Not found {n} in {mod}"
      checkKind ci
      result := result.insert n ci
      needed := needed.erase n
      let mut deps := ci.getUsedConstantsAsSet
      if let .inductInfo iv := ci then
        for x in iv.all do deps := deps.insert x
      for dep in deps do
        if result.contains dep then continue
        if table.contains dep then todo := dep :: todo
        else needed := needed.insert dep
    logFile.putStrLn s!"{mod}\t{result.size - before}\t{data.constants.size}"
  logFile.flush
  save output (output.fileStem.getD "Slice").toName result
  saveNames (output.withExtension "pending") needed
  log s!"Examined {count} modules, remaining names {needed.size}"

/-- Two modules can both generate the same equation theorem on demand.
Require equality of the complete declarations, including both proof terms. -/
def loadSlices (manifest : FilePath) : IO Table := do
  let mut tab : Table := {}
  for line in ← lines manifest do
    let block ← readPlain (FilePath.mk line)
    for (n, ci) in block do
      if let some prev := tab[n]? then
        ensure (ci.isTheorem && same prev ci) s!"Repeated incompatible declaration {n} in {detail prev ci}"
        log s!"Identical repeated theorem {n}"
      else
        tab := tab.insert n ci
  return tab

def requireExact (tab : Table) (roots : List Name) : IO Unit := do
  let mut seen : Names := {}
  let mut todo := roots
  repeat
    let n :: tail := todo | break
    todo := tail
    if seen.contains n then continue
    seen := seen.insert n
    let ci ← lookup tab n
    if let .inductInfo iv := ci then todo := iv.all ++ todo
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
  ensure (tab.size == seen.size) s!"{tab.size - seen.size} unrelated declarations"
  log s!"Exact dependency closure of {roots} verified."

def checkApplication (tab : Table) : IO Unit := do
  let _ ← propInfo tab lower
  let _ ← theoremInfo tab application
  let _ ← theoremInfo tab `EffectiveBSD.congruent_curve_central_zero
  let _ ← theoremInfo tab `EffectiveBSD.congruent_iff_rank
  let _ ← lookup tab `EffectiveBSD.CongruentNumber
  let _ ← lookup tab `OAI.NumberTheory.EllipticRank.IsLFunction
  let _ ← lookup tab `OAI.NumberTheory.EllipticRank.pointRank
  pure ()

def checkInputs (tab : Table) : IO Unit := do
  checkApplication tab
  let up ← theoremInfo tab lowerProof
  ensure (up.type == mkConst lower) "Unexpected type for the rank lower bound"
  for n in [`OAI.NumberTheory.BSD.independentPoints, `OAI.NumberTheory.BSD.RADCOM.independent] do
    let _ ← theoremInfo tab n
  log "The lower bound is proved, with independentPoints and RADCOM.independent present."

def checkFinal (tab : Table) : IO Unit := do
  checkInputs tab
  let input ← theoremInfo tab application
  let output ← theoremInfo tab conclusion
  ensure (output.type == (← peel input.type lower)) "The final statement changed"
  let b := output.value.consumeMData
  let applied := mkApp (mkConst application) (mkConst lowerProof)
  let mut ok := b == applied
  if let .lam _ _ e .implicit := b then
    if let .lam _ _ body _ := e.consumeMData then
      ok := body.consumeMData == mkApp2 applied (mkBVar 1) (mkBVar 0)
  ensure ok "Unexpected final proof term"
  log "The statement and the application of the proved lower bound match."

def validate (tab : Table) (phase : String) : IO Unit := do
  checkClosed tab
  match phase with
  | "app" =>
    checkApplication tab
    requireExact tab [application]
  | "inputs" =>
    checkInputs tab
    requireExact tab [application, lowerProof]
  | "final" =>
    checkFinal tab
    requireExact tab [conclusion]
  | "lt" =>
    let name := `OAI.NumberTheory.RankCircuits.LT.modularity
    let _ ← theoremInfo tab name
    requireExact tab [name]
  | _ => throw <| IO.userError "Expected app, lt, inputs or final"

/-- Compare every record in a smaller archive against an independently
produced larger archive, including all theorem bodies. -/
def subset (small large : Table) : IO Unit := do
  for (n, ci) in small do
    let other ← lookup large n
    ensure (same ci other) s!"Mismatch {n} in {detail ci other}"
  log s!"All {small.size} declarations match."

/-- Add just the declaration actually produced by Lean for the two-import
entry point. No definition, proof or type is constructed here. Independently
check the dependency graph, the stated type and the proof application. -/
def attach (manifest entry : FilePath) : IO Table := do
  let inputs ← loadSlices manifest
  ensure (!inputs.contains conclusion) "Final theorem already present in the input modules"
  let data ← loadData entry "single"
  let importNames := data.imports.map (·.module)
  for n in [`OAI.NumberTheory.BSD, `Family386.Residue] do
    ensure (importNames.contains n) s!"Missing direct import {n}"
  let exported ← readEntries data
  let proof ← theoremInfo exported conclusion
  let result := inputs.insert conclusion (.thmInfo proof)
  validate result "final"
  return result

def checkExport (manifest entry file : FilePath) : IO Unit := do
  let source ← attach manifest entry
  let exported ← readPlain file
  ensure (source.size == exported.size) "Export size mismatch"
  subset source exported
  validate exported "final"
  log "Checked the saved declaration types and proof bodies against the selected inputs."

/-- Identify every changed logical declaration when recompiling a batch
after a scope correction. Refuse a change to the name set. -/
def diff (old fresh out : FilePath) : IO Unit := do
  let a ← readEntries (← loadData old "split")
  let b ← readEntries (← loadData fresh "split")
  ensure (a.size == b.size) "Different batch sizes"
  let mut changes := #[]
  for (n, ci) in a do
    let ci' ← lookup b n
    if !same ci ci' then
      log s!"Changed {n} ({detail ci ci'})"
      changes := changes.push n.toString
  IO.FS.writeFile out <| String.join (changes.toList.map (· ++ "\n"))
  log s!"Different {changes.size} of {a.size}"

/-- Check the entire logical contents of the listed modules for references
to declarations that have changed, including types of generated declarations. -/
def refs (changed files : FilePath) : IO Unit := do
  let ns := (← lines changed).map String.toName
  let mut count := 0
  let mut hits := 0
  for raw in ← lines files do
    let data ← loadData (FilePath.mk raw) "split"
    for ci in data.constants do
      count := count + 1
      let deps := ci.getUsedConstantsAsSet
      for n in ns do
        if deps.contains n then
          IO.println s!"Reference {raw} {ci.name} {n}"
          hits := hits + 1
  log s!"Checked {count} declarations, found {hits} references."

end A1Slices
open A1Slices

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | ["diff", old, fresh, out] => diff old fresh out
  | ["refs", changed, files] => refs changed files
  | "graph" :: out :: mods => graph out mods
  | "range" :: files :: prev :: out :: seeds => selectRange files prev out seeds
  | ["finish", phase, files, pending, mode] =>
    let missing ← readNames pending
    ensure missing.isEmpty s!"{missing.size} unresolved names, examples {missing.toList.take 12}"
    let tab ← loadSlices files
    validate tab phase
    match mode with
    | "check" => pure ()
    | "replay" => replay tab
    | file => save (FilePath.mk file) (FilePath.mk file |>.fileStem.getD "A1Proof").toName tab
  | ["attach", files, entry, mode] =>
    let tab ← attach files entry
    match mode with
    | "check" => pure ()
    | "replay" => replay tab
    | file => save (FilePath.mk file) (FilePath.mk file |>.fileStem.getD "A1Proof").toName tab
  | ["verify", files, entry, archive] => checkExport files entry archive
  | ["audit", phase, file] => validate (← readPlain file) phase
  | ["test", phase, file] =>
    let tab ← readPlain file
    validate tab phase
    replay tab
  | ["subset", files, archive] =>
    subset (← loadSlices files) (← readPlain archive)
  | _ => throw <| IO.userError "Invalid arguments"
