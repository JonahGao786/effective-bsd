import LeanExport.Basic
import LeanExport.Parse

/-!
# Interchange checks for external kernels

Compile this tool against the selected 4.34.1 compiler and the unmodified
LeanExport writer and parser from 4.37.0. Reject incomplete exports. Check
all reconstructed types, values and recursor right-hand sides. The standard
writer strips metadata and clears the let-expression nonDep optimization.
-/

open Lean

namespace Exchange

def canonicalAux (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if let some p := (← get)[e]? then
    return p
  let x ← match e with
  | .mdata _ b => canonicalAux b
  | .lam n t b bi => returnExpr (.lam n (← canonicalAux t) (← canonicalAux b) bi)
  | .forallE n t b bi => returnExpr (.forallE n (← canonicalAux t) (← canonicalAux b) bi)
  | .letE n t v b _ => returnExpr (.letE n (← canonicalAux t) (← canonicalAux v) (← canonicalAux b) false)
  | .app f a => returnExpr (.app (← canonicalAux f) (← canonicalAux a))
  | .proj n i b => returnExpr (.proj n i (← canonicalAux b))
  | _ => pure e
  modify fun m => m.insert e x
  return x
where
  returnExpr (x : Expr) : StateM (Std.HashMap Expr Expr) Expr := pure x

deriving instance BEq for Lean.QuotKind

def canonical (e : Expr) : Expr := (canonicalAux e).run' {}

def matchInfo (a b : ConstantInfo) : Bool := Id.run do
  unless a.name == b.name && a.levelParams == b.levelParams && a.all == b.all &&
      !a.isUnsafe && !b.isUnsafe && !a.isPartial && !b.isPartial && canonical a.type == b.type do
    return false
  match a, b with
  | .thmInfo x, .thmInfo y => return canonical x.value == y.value
  | .defnInfo x, .defnInfo y => return canonical x.value == y.value && x.hints == y.hints
  | .opaqueInfo x, .opaqueInfo y => return canonical x.value == y.value
  | .axiomInfo _, .axiomInfo _ => return [`Classical.choice,`propext,`Quot.sound].contains a.name
  | .quotInfo x, .quotInfo y => return x.kind == y.kind
  | .inductInfo x, .inductInfo y =>
    return x.numParams == y.numParams && x.numIndices == y.numIndices &&
      x.ctors == y.ctors && x.numNested == y.numNested && x.isRec == y.isRec &&
      x.isReflexive == y.isReflexive
  | .ctorInfo x, .ctorInfo y =>
    return x.induct == y.induct && x.cidx == y.cidx && x.numParams == y.numParams &&
      x.numFields == y.numFields
  | .recInfo x, .recInfo y =>
    unless x.numParams == y.numParams && x.numIndices == y.numIndices &&
        x.numMotives == y.numMotives && x.numMinors == y.numMinors &&
        x.k == y.k && x.rules.length == y.rules.length do return false
    for r in x.rules, s in y.rules do
      unless r.ctor == s.ctor && r.nfields == s.nfields && canonical r.rhs == s.rhs do
        return false
    return true
  | _, _ => return false

def compare (olean json : String) (subset : Bool) : IO Unit := do
  let (mod, _) ← Lean.readModuleData olean
  unless mod.imports.isEmpty do throw <| IO.userError "Expected an import-free object"
  let stream := IO.FS.Stream.ofHandle (← IO.FS.Handle.mk json .read)
  let data ← LeanExport.parseStream stream
  IO.println s!"Decoded {data.constMap.size} declarations."
  (← IO.getStdout).flush
  let mut thms := 0
  let mut axs : List Name := []
  let mut matched := 0
  for a in mod.constants do
    if let some b := data.constMap[a.name]? then
      unless matchInfo a b do throw <| IO.userError s!"Mismatch for {a.name}"
      if a.isTheorem then thms := thms + 1
      if a matches .axiomInfo _ then axs := a.name :: axs
      matched := matched + 1
    else unless subset do
      throw <| IO.userError s!"Missing {a.name}"
  unless matched == data.constMap.size && matched > 0 do
    throw <| IO.userError "Extra or missing declarations"
  IO.println s!"Round trip matched {matched} declarations including {thms} theorems. Axioms {axs}."

end Exchange

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  match args with
  | "write" :: mod :: targets =>
    let env ← Lean.importModules #[{module := mod.toName}] {}
    let selected := if targets.isEmpty then env.constants.toList.map Prod.fst
                    else targets.map String.toName
    LeanExport.dumpEnv env (some selected)
  | ["check",olean,path] => Exchange.compare olean path false
  | ["sample",olean,path] => Exchange.compare olean path true
  | _ => throw <| IO.userError "Expected write Module [targets], check file.olean file.ndjson or sample"
