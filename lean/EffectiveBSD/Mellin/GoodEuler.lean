/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.Mellin.Order
import EffectiveBSD.GoodEuler.FiniteCorrection
import OAI.NumberTheory.BSD.Statement

/-!
# The first nonvanishing incomplete moment for Weierstrass models

The input sequence uses the good coefficients away from the discriminant
of the supplied integral model. The comparison with the original L-function
uses the finite Euler correction. The rank statement is an explicit input.
-/

noncomputable section

namespace EffectiveBSD.Mellin

open RationalPoints GoodEuler OAI.NumberTheory

variable (m : Model) [(curve m).IsElliptic] {H : ℝ}
  (hz : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖series (complexCoeff m) t‖ ≤ H * t)

section
include hz

theorem analyticOrderAt_incomplete_mellin (L : ℂ → ℂ)
    (hL : EllipticRank.IsLFunction (curve m) L) :
    analyticOrderAt (mellin (series (complexCoeff m))) 1 = analyticOrderAt L 1 := by
  have hG : AnalyticOnNhd ℂ (corrected m L) {s : ℂ | 0 < s.re} :=
    fun s _ => corrected_analytic m L hL s
  exact (analyticOrderAt_mellin_eq (complexCoeff_zero m) (complexCoeff_bound m) hz hG
    (R := 3) (fun s hs => corrected_eq_series m L hL hs)).trans (corrected_central_order m L hL)

theorem rank_isLeast_good_moment (bsd : BSD.MainStatement) :
    IsLeast {k : ℕ | moment (complexCoeff m) k ≠ 0} (Module.finrank ℤ (curve m).toAffine.Point) := by
  obtain ⟨L, hL, _⟩ := (bsd (curve m) inferInstance).1
  obtain ⟨r, hr, he⟩ := (bsd (curve m) inferInstance).2 L hL
  have hfin : Module.finrank ℤ (curve m).toAffine.Point = r := Module.finrank_eq_of_rank_eq he
  have hG : AnalyticOnNhd ℂ (corrected m L) {s : ℂ | 0 < s.re} :=
    fun s _ => corrected_analytic m L hL s
  rw [hfin]
  exact isLeast_moment (complexCoeff_zero m) (complexCoeff_bound m) hz hG (R := 3)
    (fun s hs => corrected_eq_series m L hL hs) ((corrected_central_order m L hL).trans hr)

end

theorem rank_isLeast_good_moment_of_quadratic
    (hq : ∀ t : ℝ, 0 < t → ‖series (complexCoeff m) t‖ ≤ H * t ^ 2) (bsd : BSD.MainStatement) :
    IsLeast {k : ℕ | moment (complexCoeff m) k ≠ 0} (Module.finrank ℤ (curve m).toAffine.Point) := by
  have hH : 0 ≤ H := by
    simpa only [one_pow, mul_one] using (norm_nonneg _).trans (hq 1 zero_lt_one)
  refine rank_isLeast_good_moment m (H := H) (fun t ht ht1 => (hq t ht).trans ?_) bsd
  exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right ht.le ht1) hH

end EffectiveBSD.Mellin
