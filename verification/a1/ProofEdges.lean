/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
Read a short list of edges from actual theorem bodies in the A1 proof.
-/
import Lean
open Lean

def edges : List (Name × List Name) :=
  [(`EffectiveBSD.congruent_of_mod8,
    [`EffectiveBSD.congruent_of_mod8_of_lower, `OAI.NumberTheory.BSD.rankLowerBound]),
   (`EffectiveBSD.congruent_of_mod8_of_lower,
    [`EffectiveBSD.congruent_curve_central_zero, `EffectiveBSD.congruent_iff_rank,
     `EffectiveBSD.congruent_iff_squarefreePart, `EffectiveBSD.squarefreePart_mod8_eq]),
   (`EffectiveBSD.congruent_curve_central_zero, [`EffectiveBSD.CM.exists_central_zero_OAI]),
   (`EffectiveBSD.CM.exists_central_zero_OAI,
    [`EffectiveBSD.CM.exists_central_zero, `EffectiveBSD.CM.isLFunction_iff]),
   (`EffectiveBSD.CM.isLFunction_iff, [`EffectiveBSD.CM.euler_product]),
   (`EffectiveBSD.CM.euler_product, [`EffectiveBSD.CM.localFactor_eq]),
   (`EffectiveBSD.CM.exists_central_zero, [`EffectiveBSD.CM.central_vanishing]),
   (`EffectiveBSD.CM.central_vanishing,
    [`ZInQ.Contrib.functionalEquation5, `EffectiveBSD.CM.central_six,
     `EffectiveBSD.CM.central_seven]),
   (`OAI.NumberTheory.BSD.rankLowerBound,
    [`OAI.NumberTheory.BSD.independentPoints, `OAI.NumberTheory.BSD.HasPoints.le_rank]),
   (`OAI.NumberTheory.BSD.independentPoints, [`OAI.NumberTheory.BSD.RADCOM.independent]),
   (`OAI.NumberTheory.BSD.RADCOM.independent, [`OAI.NumberTheory.EllipticRank.upper])]

unsafe def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  withImportModules #[{module := `A1Proof}] {} fun env => do
    let tab := env.constants.map₁
    unless tab.size == 451394 do throw <| IO.userError "unexpected inventory"
    IO.println "theorem\tdirect_proof_dependency"
    for (p, children) in edges do
      let some (.thmInfo thm) := tab[p]? | throw <| IO.userError s!"not a theorem {p}"
      let names := thm.value.getUsedConstants
      for c in children do
        unless names.contains c && tab.contains c do
          throw <| IO.userError s!"no direct edge from {p} to {c}"
        IO.println s!"{p}\t{c}"
