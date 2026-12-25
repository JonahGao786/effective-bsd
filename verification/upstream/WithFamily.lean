/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import OAI.NumberTheory.BSD
import OAI.NumberTheory.RankCircuits.LT.Coda
import EffectiveBSD.Small.Angles
import A3.Decide
import Executable.Decide

/-!
Optional integration with the full proofs of rank and modularity.
This file is outside the standalone build.
-/

namespace EffectiveBSD

theorem computable_congruent_number : ComputablePred CongruentNumber :=
  computable_congruent_direct_of_bsd OAI.NumberTheory.BSD.main

theorem congruent_of_mod8 {n : ℕ}
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : CongruentNumber n :=
  congruent_of_mod8_of_lower OAI.NumberTheory.BSD.rankLowerBound h

theorem solve_total (n : ℕ) :
    Executable.solve n = some (Executable.checked OAI.NumberTheory.BSD.main n) :=
  Executable.solve_eq OAI.NumberTheory.BSD.main n

theorem solve_correct (n : ℕ) :
    Executable.solve n = some true ↔ CongruentNumber n :=
  Executable.solve_iff OAI.NumberTheory.BSD.main n

theorem computable_mordell_weil_rank : Computable Kummer.codeRank :=
  computable_code_rank OAI.NumberTheory.BSD.main OAI.NumberTheory.RankCircuits.LT.modularity

theorem uniform_rank :
    ∃ r : RationalPoints.Model → ℕ, Computable r ∧
      (∀ m, (RationalPoints.curve m).IsElliptic →
        r m = Module.finrank ℤ (RationalPoints.curve m).toAffine.Point) ∧
      ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
        r (RationalPoints.ofCurve E) = Module.finrank ℤ E.toAffine.Point :=
  rank_algorithm OAI.NumberTheory.BSD.main OAI.NumberTheory.RankCircuits.LT.modularity

theorem computable_rational_cosine :
    ComputablePred (fun x : Angles.Input => Angles.Congruent x.1 x.2.1 x.2.2) :=
  computable_angle OAI.NumberTheory.BSD.main OAI.NumberTheory.RankCircuits.LT.modularity

#print axioms computable_mordell_weil_rank
#print axioms uniform_rank
#print axioms computable_rational_cosine
#print axioms solve_total
#print axioms solve_correct
#print axioms computable_congruent_number
#print axioms congruent_of_mod8

end EffectiveBSD
