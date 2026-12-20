/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import ResidueA1

#print OAI.NumberTheory.BSD.Lower
#print OAI.NumberTheory.BSD.rankLowerBound
#print EffectiveBSD.CongruentNumber
#print EffectiveBSD.congruent_of_mod8
#print axioms OAI.NumberTheory.BSD.rankLowerBound
#print axioms EffectiveBSD.congruent_of_mod8_of_lower
#print axioms EffectiveBSD.congruent_of_mod8

example : ∀ {n : ℕ}, n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 →
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧
      a * b = 2 * (n : ℚ) :=
  @EffectiveBSD.congruent_of_mod8
