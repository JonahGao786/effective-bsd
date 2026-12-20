/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
For a separately built copy of openai/math at the pin in this directory.
This optional integration file is not part of the standalone local audit.
-/
import OAI.NumberTheory.BSD
import Family386.Residue

set_option autoImplicit false
namespace EffectiveBSD

theorem congruent_of_mod8 {n : ℕ}
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : CongruentNumber n :=
  congruent_of_mod8_of_lower OAI.NumberTheory.BSD.rankLowerBound h

#print axioms EffectiveBSD.congruent_of_mod8

end EffectiveBSD
