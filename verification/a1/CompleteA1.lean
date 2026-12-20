/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.

Some external checkers require every recursor of each inductive, including
unused ones. Recover exactly the missing recursors from the kernel. Leave
the indexed proof and every original declaration in their own files.
-/
import Lean

open Lean
set_option autoImplicit false

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let dest : System.FilePath := "A1Extra.olean"
  if ← dest.pathExists then throw <| IO.userError "output exists"
  withImportModules #[{module := `A1Proof}] {} fun env => do
    let tab := env.constants.map₁
    unless tab.size == 451394 && tab.contains `EffectiveBSD.congruent_of_mod8 do
      throw <| IO.userError "unexpected input"
    for (n, c) in tab do
      if c.isUnsafe || c.isPartial ||
          (c.isAxiom && ![`propext, `Classical.choice, `Quot.sound].contains n) then
        throw <| IO.userError s!"unexpected declaration {n}"
    let k ← (← mkEmptyEnvironment).toKernelEnv.replay tab
    let mut extra := #[]
    for (name, orig) in tab do
      let some ci := k.find? name | throw <| IO.userError s!"missing {name}"
      unless ci.type == orig.type && ci.value? true == orig.value? true do
        throw <| IO.userError s!"changed type or proof {name}"
    for (n,ci) in k.constants do
      if !tab.contains n then
        let .recInfo ri := ci | throw <| IO.userError s!"unexpected extra {n}"
        unless !ri.isUnsafe && ri.all.all tab.contains do
          throw <| IO.userError s!"bad recursor {n}"
        extra := extra.push ci
    IO.println s!"Replayed {tab.size} declarations with {extra.size} generated recursors"
    (← IO.getStdout).flush
    saveModuleData dest `A1Extra
      {isModule := false, imports := #[{module := `A1Proof}], constNames := extra.map (·.name),
       constants := extra, extraConstNames := #[], entries := #[]}
