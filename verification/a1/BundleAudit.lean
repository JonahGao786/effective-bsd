/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.

Print the statements and axiom dependencies from the compiled proof alone.
This file does not load Mathlib or require a source-tree build.
-/
prelude
import A1Proof

#print OAI.NumberTheory.BSD.Lower
#print OAI.NumberTheory.BSD.rankLowerBound
#print EffectiveBSD.CongruentNumber
#print EffectiveBSD.congruent_of_mod8
#print axioms OAI.NumberTheory.BSD.rankLowerBound
#print axioms EffectiveBSD.congruent_of_mod8_of_lower
#print axioms EffectiveBSD.congruent_of_mod8
