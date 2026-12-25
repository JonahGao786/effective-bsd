/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Pointwise convergence, compact truncation error and a Lipschitz modulus
for a log-transformed Fourier series with polynomially bounded coefficients.
-/
import EffectiveBSD.B3.Box
import EffectiveBSD.B3.Kernel
import Mathlib.Analysis.Complex.RealDeriv

open Set Real Finset

namespace EffectiveBSD.B3

noncomputable def series (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, a n * (Real.exp (-(2 * Real.pi * (n : ℝ)) * t) : ℂ)

noncomputable def term (a : ℕ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  a (n+1) * (kernel n x : ℂ)

def major (C R : ℕ) : ℕ := 2 * (C+4).factorial * (3^R)^(C+3)

theorem scale_le_major (C R : ℕ) {x : ℝ} (hx : -(R : ℝ) ≤ x) :
    scale C x ≤ (major C R : ℝ) := by
  have h : (Real.exp x)⁻¹ ≤ (3 : ℝ)^R := by
    rw [← Real.exp_neg]
    exact exp_le_three_pow R (by linarith)
  unfold scale major
  push_cast
  rw [div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)

variable {a : ℕ → ℂ} {C : ℕ}

theorem norm_sum_by {f : ℕ → ℂ} {g : ℕ → ℝ} {B : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ g n) (hg : HasSum g B) : ‖∑' n, f n‖ ≤ B := by
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf hg.summable
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hf hg.summable).trans_eq hg.tsum_eq)

theorem norm_term (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C) (n : ℕ) (x : ℝ) :
    ‖term a n x‖ ≤ scale C x * weight n := by
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kernel_pos _ _)]
  refine (mul_le_mul_of_nonneg_right (ha (n+1)) (kernel_pos _ _).le).trans ?_
  push_cast
  exact kernel_bound C n x

theorem term_box (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C) (n R : ℕ) :
    Box R ((major C R : ℝ) * weight n) (term a n) := by
  have hw := weight_nonneg n
  refine ⟨by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · exact (norm_term ha n x).trans (mul_le_mul_of_nonneg_right (scale_le_major C R hx.1) hw)
  · rw [← Real.norm_eq_abs (x-y)]
    refine (convex_Icc (-(R : ℝ)) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => a (n+1) * ((kernel n t * (-arg n t) : ℝ) : ℂ))
      (fun t _ => ((kernel_deriv n t).ofReal_comp.const_mul (a (n+1))).hasDerivWithinAt)
      ?_ hy hx
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (ha (n+1)) (abs_nonneg _)).trans ?_
    push_cast
    exact (deriv_bound C n t).trans (mul_le_mul_of_nonneg_right (scale_le_major C R ht.1) hw)

theorem summable_term (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C) (x : ℝ) :
    Summable (fun n => term a n x) :=
  (sum_weight.summable.mul_left (scale C x)).of_norm_bounded (fun n => norm_term ha n x)

theorem series_exp (h0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C) (x : ℝ) :
    series a (Real.exp x) = ∑' n, term a n x := by
  let g := fun n : ℕ => a n * (Real.exp (-(2 * Real.pi * (n : ℝ)) * Real.exp x) : ℂ)
  have he : (fun n => g (n+1)) = fun n => term a n x := by
    funext n
    simp only [g, term, kernel, arg, Nat.cast_add, Nat.cast_one, neg_mul]
  have hg : Summable g := (summable_nat_add_iff 1).mp (by rw [he]; exact summable_term ha x)
  change (∑' n, g n) = _
  rw [hg.tsum_eq_zero_add, he]
  simp [g, h0]

theorem norm_series_exp (h0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C) (x : ℝ) :
    ‖series a (Real.exp x)‖ ≤ scale C x := by
  rw [series_exp h0 ha]
  simpa only [mul_one] using norm_sum_by (fun n => norm_term ha n x)
    (sum_weight.mul_left (scale C x))

theorem series_box (h0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C) (R : ℕ) :
    Box R (major C R) (fun x => series a (Real.exp x)) := by
  refine ⟨by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · exact (norm_series_exp h0 ha x).trans (scale_le_major C R hx.1)
  · rw [series_exp h0 ha, series_exp h0 ha,
      ← (summable_term ha x).tsum_sub (summable_term ha y)]
    have hs := (sum_weight.mul_left (major C R : ℝ)).mul_right |x-y|
    simpa only [mul_one] using norm_sum_by (fun n => (term_box ha n R).lip x hx y hy) hs

theorem series_tail (h0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C)
    {R : ℕ} {x : ℝ} (hx : -(R : ℝ) ≤ x) (N : ℕ) :
    ‖series a (Real.exp x) - ∑ n ∈ range N, term a n x‖ ≤
      (major C R : ℝ) / ((N : ℝ)+1) := by
  have h := summable_term ha x
  rw [series_exp h0 ha, ← h.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hw := (sum_weight_shift N).mul_left (major C R : ℝ)
  have ht : ∀ n, ‖term a (n+N) x‖ ≤ (major C R : ℝ) * weight (n+N) :=
    fun n => (norm_term ha _ _).trans
      (mul_le_mul_of_nonneg_right (scale_le_major C R hx) (weight_nonneg _))
  simpa only [← mul_div_assoc, mul_one] using norm_sum_by ht hw

end EffectiveBSD.B3
