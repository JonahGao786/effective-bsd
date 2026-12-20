/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.

Use the value of the ordinary Init-only definition A1Expected as a new theorem
type. Ask the kernel to check the original proof against that type. Import no
new assumptions or definitions from the statement file into the proof.
-/
import Lean
open Lean
set_option autoImplicit false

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


/-- Compare the meaning of every symbol of the separately elaborated
    proposition with the corresponding declaration from the installed Init. -/
def compareSymbols (env core : Environment) (statement : Expr) : IO Unit := do
  let mut todo := statement.getUsedConstants.toList
  let mut seen : NameSet := {}
  while let name :: rest := todo do
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some original := core.find? name | throw <| IO.userError s!"missing in Init: {name}"
    let some actual := env.find? name | throw <| IO.userError s!"missing in A1Proof: {name}"
    unless same original actual do throw <| IO.userError s!"changed declaration: {name}"
    if let .inductInfo iv := original then todo := iv.all ++ todo
    for n in original.getUsedConstantsAsSet do
      unless seen.contains n do todo := n :: todo
  IO.println s!"Compared {seen.toList.length} declarations from Init."

unsafe def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected the Init-only Target.olean"
  let (data, _) ← readModuleData path
  let some (.defnInfo goal) := data.constants.find? (·.name == `A1Expected)
    | throw <| IO.userError "missing expected proposition"
  unless goal.type == mkSort .zero && goal.levelParams.isEmpty do
    throw <| IO.userError "expected a closed proposition"
  initSearchPath (← findSysroot)
  withImportModules #[{module := `A1Proof}] {} fun env => do
    let some (.thmInfo proof) := env.find? `EffectiveBSD.congruent_of_mod8
      | throw <| IO.userError "missing residue theorem"
    unless env.constants.map₁.size == 451394 && !env.contains `A1Expected do
      throw <| IO.userError "unexpected input"
    withImportModules #[{module := `Init}] {} fun core => compareSymbols env core goal.value
    let check : Name → Expr → IO Unit := fun name body => do
      let decl := Declaration.thmDecl { name, levelParams := [], type := goal.value, value := body }
      match env.toKernelEnv.addDeclCore 0 0 decl none with
      | .ok _ => IO.println s!"Kernel check succeeded for {name}"
      | .error ex => throw <| IO.userError s!"Kernel check failed for {name}: {← ex.toMessageData {} |>.toString}"
    check `A1TypeCheck (mkConst proof.name)
    check `A1BodyCheck proof.value
