/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Uniform estimates for the transformed real Fourier kernel, including
its first derivative. All majorants have explicit summation formulas.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter Topology Real Finset

namespace EffectiveBSD.B3

noncomputable def weight (n : ℕ) : ℝ := 1 / ((n : ℝ)+1) - 1 / ((n : ℝ)+2)

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem weight_inv (n : ℕ) : 1 / ((n : ℝ) + 1)^3 ≤ 2 * weight n := by
  have h : 1 ≤ (n : ℝ) + 1 := by simp
  refine (one_div_le_one_div_of_le (by positivity : 0 < ((n : ℝ)+1)^2)
    (pow_le_pow_right₀ h (by norm_num : 2 ≤ 3))).trans ?_
  unfold weight
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem partial_weight (M N : ℕ) :
    ∑ n ∈ range N, weight (n+M) = 1 / ((M : ℝ)+1) - 1 / (((N+M : ℕ) : ℝ)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, weight]
    push_cast
    ring

theorem sum_weight_shift (M : ℕ) :
    HasSum (fun n => weight (n+M)) (1 / ((M : ℝ)+1)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => weight_nonneg _) _).mpr
  simp_rw [partial_weight]
  have h : Tendsto (fun n : ℕ => 1 / (((n+M : ℕ) : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (tendsto_atTop_mono (fun n => Nat.le_add_right n M) tendsto_id)
  simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / ((M : ℝ)+1))).sub h

theorem sum_weight : HasSum weight 1 := by simpa using sum_weight_shift 0

noncomputable def arg (n : ℕ) (x : ℝ) : ℝ :=
  2 * Real.pi * ((n : ℝ)+1) * Real.exp x

noncomputable def kernel (n : ℕ) (x : ℝ) : ℝ := Real.exp (-(arg n x))

noncomputable def scale (C : ℕ) (x : ℝ) : ℝ :=
  2 * ((C+4).factorial : ℝ) / (Real.exp x)^(C+3)

theorem arg_pos (n : ℕ) (x : ℝ) : 0 < arg n x := by unfold arg; positivity

theorem kernel_pos (n : ℕ) (x : ℝ) : 0 < kernel n x := Real.exp_pos _

theorem scale_nonneg (C : ℕ) (x : ℝ) : 0 ≤ scale C x := by unfold scale; positivity

theorem arg_lower (n : ℕ) (x : ℝ) : ((n : ℝ)+1) * Real.exp x ≤ arg n x := by
  unfold arg
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact le_mul_of_one_le_left (by positivity) (by linarith [Real.two_le_pi])

theorem kernel_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (kernel n) (kernel n x * (-arg n x)) x := by
  exact (((Real.hasDerivAt_exp x).const_mul (2 * Real.pi * ((n : ℝ)+1))).neg).exp

theorem exp_factorial (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x^j * Real.exp (-x) ≤ (j.factorial : ℝ) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp x hx j)

theorem majorant (C n : ℕ) (x : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (h : arg n x ^ (C+3) * u ≤ ((C+4).factorial : ℝ)) :
    ((n : ℝ)+1)^C * u ≤ scale C x * weight n := by
  have hb := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (arg_lower n x) (C+3)) hu).trans h
  rw [mul_pow, pow_add ((n : ℝ)+1) C] at hb
  calc
    _ ≤ ((C+4).factorial : ℝ) / (Real.exp x)^(C+3) * (1 / ((n : ℝ)+1)^3) := by
      rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
      exact le_trans (le_of_eq (by ring)) hb
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (weight_inv n) (by positivity)).trans ?_
      unfold scale
      exact le_of_eq (by ring)

theorem kernel_bound (C n : ℕ) (x : ℝ) :
    ((n : ℝ)+1)^C * kernel n x ≤ scale C x * weight n := by
  refine majorant C n x (kernel_pos _ _).le ?_
  exact (exp_factorial (C+3) (arg_pos n x).le).trans
    (by exact_mod_cast Nat.factorial_le (show C+3 ≤ C+4 by omega))

theorem deriv_bound (C n : ℕ) (x : ℝ) :
    ((n : ℝ)+1)^C * |kernel n x * (-arg n x)| ≤ scale C x * weight n := by
  rw [abs_mul, abs_neg, abs_of_pos (kernel_pos n x), abs_of_pos (arg_pos n x)]
  refine majorant C n x (mul_nonneg (kernel_pos _ _).le (arg_pos _ _).le) ?_
  rw [mul_comm (kernel n x), ← mul_assoc, ← pow_succ]
  exact exp_factorial (C+4) (arg_pos n x).le

end EffectiveBSD.B3
