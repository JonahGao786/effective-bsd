/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
Mathematical proof and Lean formalization by GPT-6.3 Astra in Codex
-/
import OAI.NumberTheory.BSD
import Family386.Residue

/-!
# Congruent numbers in the three residue classes

The imported rank lower bound supplies the unique mathematical input to
`congruent_of_mod8_of_lower`. The residue condition already implies positivity.
-/

namespace EffectiveBSD

theorem congruent_of_mod8 {n : ℕ}
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : CongruentNumber n :=
  congruent_of_mod8_of_lower OAI.NumberTheory.BSD.rankLowerBound h

end EffectiveBSD
