/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import OAI.NumberTheory.BSD
import A3.Decide
import Executable.Decide

/-!
Optional integration with the entire proof of the rank theorem.
This file is outside the standalone build. It requires the real BSD implementation.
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

#print axioms solve_total
#print axioms solve_correct
#print axioms computable_congruent_number
#print axioms congruent_of_mod8

end EffectiveBSD
