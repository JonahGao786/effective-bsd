/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A quantitative small-t estimate for finite linear combinations of scaled
series satisfying a weight-two Fricke bound. The bound does not require
knowledge of the true sign or level, only a common majorant.
-/
import EffectiveBSD.B3.Envelope

open Real Finset
open EffectiveBSD.A3

namespace EffectiveBSD.B3

theorem envelope_antitone (C : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    envelope C y ≤ envelope C x := by
  refine (envelope_summable C (hx.trans_le hxy)).tsum_le_tsum
    (fun n => ?_) (envelope_summable C hx)
  gcongr

theorem norm_series_le_envelope {a : ℕ → ℂ} {C : ℕ}
    (h0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C) {t : ℝ} (ht : 0 < t) :
    ‖series a t‖ ≤ envelope C t := by
  have he := series_exp h0 ha (Real.log t)
  rw [Real.exp_log ht] at he
  rw [he]
  refine norm_sum_by (fun n => ?_) (envelope_summable C ht).hasSum
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kernel_pos _ _)]
  refine mul_le_mul ?_ ?_ (kernel_pos _ _).le (by positivity)
  · simpa only [Nat.cast_add, Nat.cast_one] using ha (n+1)
  · exact Real.exp_le_exp.mpr (neg_le_neg (by
      simpa only [Real.exp_log ht] using arg_lower n (Real.log t)))

def frickeBudget (C D : ℕ) : ℕ := smallConstant C (D^2) (D^3)

theorem comp_frickeBudget {α : Type} [Primcodable α] (C : ℕ)
    {D : α → ℕ} (hD : Computable D) : Computable (fun m => frickeBudget C (D m)) :=
  comp_smallConstant C (npow hD (.const 2)) (npow hD (.const 3))

theorem scaled_bound {g : ℝ → ℂ} {C D N d : ℕ} {t : ℝ} {c : ℂ}
    (hN : 0 < N) (hD : N ≤ D)
    (hg : ∀ u, 0 < u → ‖g u‖ ≤ envelope C u)
    (hfr : ∀ u, 0 < u → ‖g u‖ ≤ 1 / ((N : ℝ)*u^2) * ‖g (1 / ((N : ℝ)*u))‖)
    (hd : 1 ≤ d) (hd' : d ≤ D^2) (hc : ‖c‖ ≤ (d : ℝ)^2) (ht : 0 < t) :
    ‖c * g ((d : ℝ)*t)‖ ≤ 1 / t^2 * envelope C (1 / (((D^3 : ℕ) : ℝ)*t)) := by
  have hD0 : 0 < D := hN.trans_le hD
  have hl : (N : ℝ)*((d : ℝ)*t) ≤ ((D^3 : ℕ) : ℝ)*t := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ht.le
    exact_mod_cast (Nat.mul_le_mul hD hd').trans_eq (by ring : D * D^2 = D^3)
  have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  rw [norm_mul]
  refine (mul_le_mul hc (hfr _ (by positivity)) (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_pow]
    exact le_mul_of_one_le_left (by positivity) h1
  · exact (hg _ (by positivity)).trans
      (envelope_antitone C (by positivity) (one_div_le_one_div_of_le (by positivity) hl))

/-- Only D enters the result. The level, support and coefficients may be
existential witnesses in an ordinary mathematical argument. -/
theorem small_of_fricke {g : ℝ → ℂ} {C D N : ℕ} {t : ℝ}
    {s : Finset ℕ} {c : ℕ → ℂ} {z : ℂ}
    (hN : 0 < N) (hD : N ≤ D)
    (hg : ∀ u, 0 < u → ‖g u‖ ≤ envelope C u)
    (hfr : ∀ u, 0 < u → ‖g u‖ ≤ 1 / ((N : ℝ)*u^2) * ‖g (1 / ((N : ℝ)*u))‖)
    (hd : ∀ d ∈ s, 1 ≤ d ∧ d ≤ D^2)
    (hc : ∀ d ∈ s, ‖c d‖ ≤ (d : ℝ)^2)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hz : z = ∑ d ∈ s, c d * g ((d : ℝ)*t)) :
    ‖z‖ ≤ (frickeBudget C D : ℝ) * t := by
  have hD0 : 0 < D := hN.trans_le hD
  have hcard : s.card ≤ D^2 := by
    have h : s ⊆ Icc 1 (D^2) := fun d h => Finset.mem_Icc.mpr (hd d h)
    simpa using Finset.card_le_card h
  refine small_of_envelope (C := C) (H := D^2) (D := D^3) (by positivity) ht ht' ?_
  rw [hz]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun d h => scaled_bound hN hD hg hfr
    (hd d h).1 (hd d h).2 (hc d h) ht)).trans ?_)
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc, mul_one]
  have hnonneg : 0 ≤ envelope C (1 / (((D^3 : ℕ) : ℝ)*t)) :=
    (norm_nonneg _).trans (hg _ (by positivity))
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)) hnonneg

end EffectiveBSD.B3
