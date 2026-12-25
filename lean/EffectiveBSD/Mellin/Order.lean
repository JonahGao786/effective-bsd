/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.Mellin.Identity
import EffectiveBSD.Mellin.Logs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Recovering central order from unscaled logarithmic moments

A function analytic in the right half-plane is determined there by any
right half-plane on which it agrees with the Dirichlet series. The gamma
factor and any extra Euler factors that are analytic and nonzero at one
preserve the order. The agreeing half-plane can be arbitrarily far right.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace EffectiveBSD.Mellin

def moment (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), series a t * (Real.log t : ℂ) ^ k

theorem analyticOnNhd_factor : AnalyticOnNhd ℂ factor {s : ℂ | 0 < s.re} := by
  have hp : Differentiable ℂ (fun s : ℂ => ((2 * Real.pi : ℝ) : ℂ) ^ (-s)) := by
    intro s
    exact differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
  have hg : AnalyticOnNhd ℂ Complex.Gamma {s : ℂ | 0 < s.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
    intro s hs
    refine (Complex.differentiableAt_Gamma s ?_).differentiableWithinAt
    rintro n rfl
    change 0 < (-(n : ℂ)).re at hs
    rw [Complex.neg_re, Complex.natCast_re] at hs
    exact not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n)) hs
  exact fun s hs => (hp.analyticAt s).mul (hg s hs)

theorem factor_one_ne_zero : factor 1 ≠ 0 := by
  have hc : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [factor, Complex.cpow_def_of_ne_zero hc, Complex.Gamma_one, mul_one]
  exact Complex.exp_ne_zero _

variable {a : ℕ → ℂ} {C : ℕ} {H : ℝ}
  (h0 : a 0 = 0) (ha : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ) ^ C)
  (hz : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖series a t‖ ≤ H * t)

include h0 ha hz

theorem analyticOnNhd_mellin_series :
    AnalyticOnNhd ℂ (mellin (series a)) {s : ℂ | 0 < s.re} :=
  analyticOnNhd_mellin (continuousOn_series ha) (series_isBigO_exp h0 ha) hz

theorem mellinConvergent_series {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (series a) s := by
  simpa only [logs_zero] using
    logs_convergent (continuousOn_series ha) (series_isBigO_exp h0 ha) hz 0 hs

theorem integrableOn_moment (k : ℕ) :
    IntegrableOn (fun t : ℝ => series a t * (Real.log t : ℂ) ^ k) (Ioi 0) :=
  integrableOn_log_moment (continuousOn_series ha) (series_isBigO_exp h0 ha) hz k

theorem iteratedDeriv_eq_moment (k : ℕ) :
    iteratedDeriv k (mellin (series a)) 1 = moment a k :=
  iteratedDeriv_mellin_one (continuousOn_series ha) (series_isBigO_exp h0 ha) hz k

variable {G : ℂ → ℂ} {R : ℝ}
  (hG : AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re})
  (hmatch : ∀ s : ℂ, R < s.re → G s = LSeries a s)

section
include hG hmatch

theorem eqOn_mellin_factor :
    EqOn (mellin (series a)) (factor * G) {s : ℂ | 0 < s.re} := by
  let cut := max R ((C : ℝ) + 1)
  let q : ℂ := ↑(cut + 1)
  have hq : cut < q.re := by simpa only [q, Complex.ofReal_re] using lt_add_one cut
  have hq0 : q ∈ {s : ℂ | 0 < s.re} :=
    lt_trans (lt_of_lt_of_le (by positivity : 0 < (C : ℝ) + 1) (le_max_right _ _)) hq
  refine (analyticOnNhd_mellin_series h0 ha hz).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_factor.mul hG) (convex_halfSpace_re_gt 0).isPreconnected hq0 ?_
  have hU : {s : ℂ | cut < s.re} ∈ 𝓝 q :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hq
  filter_upwards [hU] with s hs
  have hs' : cut < s.re := hs
  rw [Pi.mul_apply, hmatch s ((le_max_left _ _).trans_lt hs')]
  exact mellin_eq_LSeries h0 ha ((le_max_right _ _).trans_lt hs')

theorem analyticOrderAt_mellin_eq :
    analyticOrderAt (mellin (series a)) 1 = analyticOrderAt G 1 := by
  have hU : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have he : mellin (series a) =ᶠ[𝓝 (1 : ℂ)] factor * G := by
    filter_upwards [hU] with s hs
    exact eqOn_mellin_factor h0 ha hz hG hmatch hs
  have hf := analyticOnNhd_factor 1 (by simp)
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hf (hG 1 (by simp)),
    hf.analyticOrderAt_eq_zero.mpr factor_one_ne_zero, zero_add]

theorem analyticOrderAt_eq_iff_moments (r : ℕ) :
    analyticOrderAt G 1 = (r : ℕ∞) ↔
      (∀ k < r, moment a k = 0) ∧ moment a r ≠ 0 := by
  rw [← analyticOrderAt_mellin_eq h0 ha hz hG hmatch,
    analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticOnNhd_mellin_series h0 ha hz 1
      (by simp))]
  simp_rw [iteratedDeriv_eq_moment h0 ha hz]

theorem isLeast_moment {r : ℕ} (hr : analyticOrderAt G 1 = (r : ℕ∞)) :
    IsLeast {k : ℕ | moment a k ≠ 0} r := by
  have h := (analyticOrderAt_eq_iff_moments h0 ha hz hG hmatch r).mp hr
  exact ⟨h.2, fun k he => Nat.le_of_not_lt fun hk => he (h.1 k hk)⟩

end

variable {L P : ℂ → ℂ} (hL : Differentiable ℂ L)
  (hP : AnalyticOnNhd ℂ P {s : ℂ | 0 < s.re}) (hp : P 1 ≠ 0)
  (hprod : ∀ s : ℂ, R < s.re → L s * P s = LSeries a s)

include hL hP hp hprod

/-- Removing finitely many Euler factors may change the values but
preserves the order when their inverse product is nonzero at one. -/
theorem analyticOrderAt_mellin_eq_of_product :
    analyticOrderAt (mellin (series a)) 1 = analyticOrderAt L 1 := by
  have hL' : AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re} := fun s _ => hL.analyticAt s
  have hP' := hP 1 (by simp)
  rw [analyticOrderAt_mellin_eq h0 ha hz (G := L * P) (hL'.mul hP) hprod,
    analyticOrderAt_mul (hL.analyticAt 1) hP', hP'.analyticOrderAt_eq_zero.mpr hp, add_zero]

theorem isLeast_moment_of_product {r : ℕ} (hr : analyticOrderAt L 1 = (r : ℕ∞)) :
    IsLeast {k : ℕ | moment a k ≠ 0} r := by
  have hL' : AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re} := fun s _ => hL.analyticAt s
  refine isLeast_moment h0 ha hz (G := L * P) (hL'.mul hP) hprod ?_
  have hP' := hP 1 (by simp)
  rw [analyticOrderAt_mul (hL.analyticAt 1) hP', hP'.analyticOrderAt_eq_zero.mpr hp, add_zero, hr]

end EffectiveBSD.Mellin
