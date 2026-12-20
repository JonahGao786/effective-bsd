/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
Count unique declarations in the actual imported package seen by leanchecker.
-/
import Lean
open Lean
set_option autoImplicit false

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{module := `A1Proof}] {} fun env => do
    let tab := env.constants.map₁
    let mut ctors := 0
    let mut recs := 0
    let mut mutualExtra := 0
    let mut quotients := 0
    let mut thms := 0
    let mut inductives := 0
    let mut axioms : List Name := []
    for (name, ci) in tab do
      if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial {ci.name}"
      match ci with
      | .ctorInfo _ => ctors := ctors + 1
      | .recInfo _ => recs := recs + 1
      | .axiomInfo _ => axioms := name :: axioms
      | .quotInfo _ => quotients := quotients + 1
      | .thmInfo _ => thms := thms + 1
      | .inductInfo iv =>
        inductives := inductives + 1
        if iv.all.head? != some iv.name then mutualExtra := mutualExtra + 1
      | _ => pure ()
    for n in [`OAI.NumberTheory.BSD.rankLowerBound, `EffectiveBSD.congruent_of_mod8_of_lower,
              `EffectiveBSD.congruent_of_mod8] do
      let some ci := tab[n]? | throw <| IO.userError s!"Missing {n}"
      unless ci.isTheorem do throw <| IO.userError s!"Expected theorem {n}"
    unless tab.size == 451394 && thms == 347388 && quotients == 4 && axioms.length == 3 &&
        [`propext,`Classical.choice,`Quot.sound].all axioms.contains do
      throw <| IO.userError s!"Unexpected inventory {tab.size} declarations, {thms} theorems, {axioms}"
    IO.println s!"A1Proof: {tab.size} constants, {thms} theorems, {inductives} inductives, {quotients} quotient constants"
    IO.println s!"Axioms {axioms}"
    IO.println s!"Constructors {ctors}, recursors {recs}, extra members of mutual blocks {mutualExtra}"
    IO.println s!"Expected lean4lean addDecl calls {tab.size - ctors - recs - mutualExtra}"
