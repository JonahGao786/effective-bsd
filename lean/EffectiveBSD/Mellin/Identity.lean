/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Mellin.Series
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# The unscaled exponential expansion and its Dirichlet series

The polynomial majorant suffices for absolute convergence. The Mellin
identity on this initial half-plane does not need a separate bound at zero.
-/

noncomputable section

namespace EffectiveBSD.Mellin

def factor (s : ℂ) : ℂ := ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s

variable {a : ℕ → ℂ} {C : ℕ} {s : ℂ}

theorem dirichlet_summable (ha : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ) ^ C)
    (hs : (C : ℝ) + 1 < s.re) : LSeriesSummable a s := by
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n _ => ?_⟩
  simpa only [add_sub_cancel_right, Real.rpow_natCast, one_mul] using ha n

theorem norm_dirichlet_summable (h0 : a 0 = 0) (ha : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ) ^ C)
    (hs : (C : ℝ) + 1 < s.re) : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ s.re := by
  have h : Summable (LSeries.term a s) := dirichlet_summable ha hs
  refine h.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · simp [hn, h0]
  · rw [ite_eq_right hn]

theorem mellin_eq_LSeries (h0 : a 0 = 0) (ha : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ) ^ C)
    (hs : (C : ℝ) + 1 < s.re) :
    mellin (series a) s = factor s * LSeries a s := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hsum : Summable fun n : ℕ => ‖a n‖ / (2 * Real.pi * (n : ℝ)) ^ s.re := by
    refine ((norm_dirichlet_summable h0 ha hs).div_const ((2 * Real.pi) ^ s.re)).congr
      fun n => ?_
    rw [Real.mul_rpow hp.le (Nat.cast_nonneg _), div_div, mul_comm ((n : ℝ) ^ s.re)]
  have hpos : 0 < s.re := (by positivity : (0 : ℝ) < (C : ℝ) + 1).trans hs
  have hm := hasSum_mellin (a := a) (F := series a) (p := fun n => 2 * Real.pi * (n : ℝ))
    (fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · exact Or.inl h0
      · exact Or.inr (by positivity)) hpos
    (fun _ ht => (series_summable ha ht).hasSum) hsum
  rw [← hm.tsum_eq, LSeries_def₀ h0, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hp.le (Nat.cast_nonneg _),
    Complex.ofReal_natCast, factor, Complex.cpow_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end EffectiveBSD.Mellin
