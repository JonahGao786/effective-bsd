/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The cyclotomic obstruction

A primitive m-th root fixed by every squared automorphism forces
m to divide r²−1 for each r coprime to m.
-/

noncomputable section

namespace EffectiveBSD.Level

open IntermediateField Polynomial
open OAI.NumberTheory.Transcendence

variable {m r d : ℕ} {ζ : ℂ}

theorem primitive_automorphism (hm : 0 < m) (hz : IsPrimitiveRoot ζ m)
    (hr : r.Coprime m) : ∃ σ : ℂ ≃+* ℂ, σ ζ = ζ^r := by
  have hi : IsIntegral ℚ ζ := (hz.isIntegral hm).tower_top
  have he : minpoly ℚ ζ = minpoly ℚ (ζ^r) :=
    (cyclotomic_eq_minpoly_rat hz hm).symm.trans
      (cyclotomic_eq_minpoly_rat (hz.pow_of_coprime r hr) hm)
  let pb := adjoin.powerBasis hi
  have hh : aeval (ζ^r) (minpoly ℚ pb.gen) = 0 := by
    dsimp only [pb]
    rw [adjoin.powerBasis_gen, minpoly_gen, he]
    exact minpoly.aeval _ _
  obtain ⟨σ, hσ⟩ := Fields.exists_extend_adjoin (Set.finite_singleton ζ) (pb.lift _ hh)
  exact ⟨σ.toRingEquiv, (hσ pb.gen).trans (pb.lift_gen _ hh)⟩

theorem cyclotomic_obstruction (hm : 0 < m) (hz : IsPrimitiveRoot ζ m)
    (hs : ∀ σ : ℂ ≃+* ℂ, σ (σ ζ) = ζ) (hr : r.Coprime m) (hd : r*r = d+1) :
    m ∣ d := by
  obtain ⟨σ,hσ⟩ := primitive_automorphism hm hz hr
  have h := hs σ
  rw [hσ, map_pow, hσ, ← pow_mul, hd, pow_succ] at h
  exact hz.dvd_of_pow_eq_one _ ((mul_left_eq_self₀.mp h).resolve_right (hz.ne_zero hm.ne'))

end EffectiveBSD.Level
