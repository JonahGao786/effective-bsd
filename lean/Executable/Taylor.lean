/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A rational Taylor recurrence for exp on the unit disk. Each new term costs
one complex multiplication and one division by a positive integer.
-/
import Executable.Round
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

open Filter Topology Finset

namespace EffectiveBSD.Executable

def taylor (w : G) : ℕ → G × G
  | 0 => ((1,0),(1,0))
  | n+1 =>
    let b := taylor w n
    let t := div (mul b.2 w) ((n : ℚ)+1)
    (b.1 + t, t)

theorem taylor_eq (w : G) (s : ℕ) :
    val (taylor w s).1 = ∑ k ∈ range (s+1), val w ^ k / k.factorial ∧
    val (taylor w s).2 = val w ^ s / s.factorial := by
  induction s with
  | zero => simp [taylor, val_mk]
  | succ n ih =>
    have ht : val (div (mul (taylor w n).2 w) ((n : ℚ)+1)) =
        val w ^ (n+1) / (n+1).factorial := by
      rw [val_div, val_mul, ih.2, Nat.factorial_succ, pow_succ]
      push_cast
      simp only [div_eq_mul_inv, mul_inv]
      ring
    refine ⟨?_, ht⟩
    rw [taylor, sum_range_succ]
    exact (val_add _ _).trans (congrArg₂ (· + ·) ih.1 ht)

def taylorError (s : ℕ) : ℚ := 2 / ((s+1).factorial : ℚ)

theorem taylorError_lim :
    Tendsto (fun s => (taylorError s : ℝ)) atTop (𝓝 0) := by
  have h := ((Real.summable_pow_div_factorial 1).tendsto_atTop_zero.comp
    (tendsto_add_atTop_nat 1)).const_mul 2
  simpa [taylorError, Function.comp_apply, div_eq_mul_inv] using h

theorem taylor_bound (w : G) (s : ℕ) (hw : ‖val w‖ ≤ 1) :
    ‖Complex.exp (val w) - val (taylor w s).1‖ ≤ (taylorError s : ℝ) := by
  have h : ‖val w‖ / ((s+1).succ : ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) s]
  rw [(taylor_eq w s).1, taylorError, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
  refine (Complex.exp_bound' h).trans ?_
  rw [mul_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (norm_nonneg _) hw)) (by positivity)

end EffectiveBSD.Executable
