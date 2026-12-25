/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential series with polynomially bounded coefficients

On each closed ray bounded away from zero the series converges uniformly.
A separate estimate uses the vanishing of its constant term.
-/

noncomputable section

open Filter Set Asymptotics
open scoped Topology

namespace EffectiveBSD.Mellin

def series (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, a n * (Real.exp (-(2 * Real.pi * (n : ℝ)) * t) : ℂ)

variable {a : ℕ → ℂ} {C : ℕ}

private theorem term_bound (ha : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ) ^ C)
    {u t : ℝ} (htu : u ≤ t) (n : ℕ) :
    ‖a n * (Real.exp (-(2 * Real.pi * (n : ℝ)) * t) : ℂ)‖ ≤
      (n : ℝ) ^ C * Real.exp (-(2 * Real.pi * u) * n) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  refine mul_le_mul (ha n) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  calc
    _ ≤ -(2 * Real.pi * (n : ℝ)) * u :=
      mul_le_mul_of_nonpos_left htu (neg_nonpos.mpr (by positivity))
    _ = _ := by ring

theorem series_summable (ha : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ) ^ C) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => a n * (Real.exp (-(2 * Real.pi * (n : ℝ)) * t) : ℂ) :=
  (Real.summable_pow_mul_exp_neg_nat_mul C (by positivity : 0 < 2 * Real.pi * t)).of_norm_bounded
    (term_bound ha le_rfl)

theorem continuousOn_series (ha : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ) ^ C) :
    ContinuousOn (series a) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun t ht => ?_
  obtain ⟨u, hu, hut⟩ := exists_between (show 0 < t from ht)
  have h : ContinuousOn (series a) (Ici u) := by
    unfold series
    exact continuousOn_tsum (fun _ => by fun_prop)
      (Real.summable_pow_mul_exp_neg_nat_mul C (by positivity : 0 < 2 * Real.pi * u))
      (fun n _ htu => term_bound ha htu n)
  exact h.continuousAt (Ici_mem_nhds hut)

private theorem term_bound_exp (h0 : a 0 = 0) (ha : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ) ^ C)
    {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    ‖a n * (Real.exp (-(2 * Real.pi * (n : ℝ)) * t) : ℂ)‖ ≤
      (n : ℝ) ^ C * Real.exp (-Real.pi * n) * Real.exp (-Real.pi * t) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [h0, zero_mul, norm_zero]
    positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hb : (n : ℝ) + t ≤ 2 * n * t := by
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right hn' (zero_le_one.trans ht)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
    mul_assoc ((n : ℝ) ^ C), ← Real.exp_add]
  exact mul_le_mul (ha n)
    (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]))
    (Real.exp_pos _).le (by positivity)

theorem series_isBigO_exp (h0 : a 0 = 0) (ha : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ) ^ C) :
    series a =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t) := by
  refine isBigO_iff.mpr ⟨∑' n : ℕ, (n : ℝ) ^ C * Real.exp (-Real.pi * n), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.norm_eq_abs, Real.abs_exp, ← tsum_mul_right]
  have hm := (series_summable ha (zero_lt_one.trans_le ht)).norm
  exact (norm_tsum_le_tsum_norm hm).trans (hm.tsum_le_tsum (term_bound_exp h0 ha ht)
    ((Real.summable_pow_mul_exp_neg_nat_mul C Real.pi_pos).mul_right _))

end EffectiveBSD.Mellin
