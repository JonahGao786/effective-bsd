/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Logarithmic coordinates remove the singular endpoint. Multiplication by
a polynomial in the new coordinate preserves effective exponential tails.
-/
import EffectiveBSD.B3.Series
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Set Real MeasureTheory

namespace EffectiveBSD.B3

noncomputable def moment (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), series a t * (Real.log t : ℂ)^k

noncomputable def lift (a : ℕ → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  (Real.exp x : ℂ) * (series a (Real.exp x) * (x : ℂ)^k)

def cap (C R k : ℕ) : ℕ := 2 * 3^R * (2 * major C R * ((k+1) * (R+1)^k))

theorem moment_eq_integral (a : ℕ → ℂ) (k : ℕ) :
    moment a k = ∫ x : ℝ, lift a k x := by
  rw [moment, ← integral_comp_exp]
  simp only [Real.log_exp, Complex.real_smul, lift]

variable {a : ℕ → ℂ} {C H : ℕ}

theorem lift_box (h0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C) (R k : ℕ) :
    Box R (cap C R k) (lift a k) := by
  have h := (exp_box R).mul ((series_box h0 ha R).mul (power_box R k))
  unfold lift
  simpa only [cap, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h

theorem continuous_lift (h0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C) (k : ℕ) :
    Continuous (lift a k) :=
  continuous_of_boxes (B := fun R => (cap C R k : ℝ)) (fun R => lift_box h0 ha R k)

theorem norm_lift (a : ℕ → ℂ) (k : ℕ) (x : ℝ) :
    ‖lift a k x‖ = Real.exp x * (‖series a (Real.exp x)‖ * |x|^k) := by
  simp only [lift, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem abs_pow_bound (x : ℝ) (k : ℕ) : |x|^k ≤ (k.factorial : ℝ) * Real.exp |x| :=
  (div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp _ (abs_nonneg x) k)

theorem norm_lift_neg (hs : ∀ t, 0 < t → t ≤ 1 → ‖series a t‖ ≤ (H : ℝ) * t)
    (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    ‖lift a k x‖ ≤ (H : ℝ) * k.factorial * Real.exp x := by
  rw [norm_lift]
  have hp := abs_pow_bound x k
  conv_rhs at hp => rw [abs_of_nonpos hx]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (hs _ (Real.exp_pos x) (Real.exp_le_one_iff.mpr hx)) hp (by positivity)
    (by positivity)) (Real.exp_pos _).le).trans ?_
  rw [Real.exp_neg]
  exact le_of_eq (by field_simp)

theorem norm_lift_pos (h0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C)
    (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖lift a k x‖ ≤ 2 * ((C+4).factorial : ℝ) * k.factorial * Real.exp (-x) := by
  rw [norm_lift]
  have hp := abs_pow_bound x k
  conv_rhs at hp => rw [abs_of_nonneg hx]
  have hf : ‖series a (Real.exp x)‖ ≤ 2 * ((C+4).factorial : ℝ) / (Real.exp x)^3 :=
    (norm_series_exp h0 ha x).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hx) (by omega)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hf hp (by positivity)
    (by positivity)) (Real.exp_pos _).le).trans ?_
  rw [Real.exp_neg]
  exact le_of_eq (by field_simp)

end EffectiveBSD.B3
