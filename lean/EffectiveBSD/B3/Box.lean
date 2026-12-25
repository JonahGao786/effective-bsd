/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Compact norm and Lipschitz estimates for the real coordinate x = log t.
-/
import A3.Arithmetic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Real

namespace EffectiveBSD.B3

/-- One constant controls both the supremum and a Lipschitz modulus. -/
structure Box (R B : ℝ) (f : ℝ → ℂ) : Prop where
  nonneg : 0 ≤ B
  size : ∀ x ∈ Icc (-R) R, ‖f x‖ ≤ B
  lip : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ‖f x - f y‖ ≤ B * |x - y|

namespace Box

variable {R B D : ℝ} {f g : ℝ → ℂ}

theorem continuousOn (h : Box R B f) : ContinuousOn f (Icc (-R) R) := by
  have hL : LipschitzOnWith ⟨B,h.nonneg⟩ f (Icc (-R) R) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x hx y hy
    rw [Real.norm_eq_abs]
    exact h.lip x hx y hy
  exact hL.continuousOn

theorem mul (hf : Box R B f) (hg : Box R D g) :
    Box R (2 * B * D) (fun t => f t * g t) := by
  have hB := hf.nonneg
  have hD := hg.nonneg
  refine ⟨by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (hf.size x hx) (hg.size x hx) (norm_nonneg _) hB).trans
      (mul_le_mul_of_nonneg_right (by linarith) hD)
  · rw [show f x * g x - f y * g y =
        f x * (g x - g y) + (f x - f y) * g y by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add
      (mul_le_mul (hf.size x hx) (hg.lip x hx y hy) (norm_nonneg _) hB)
      (mul_le_mul (hf.lip x hx y hy) (hg.size y hy) (norm_nonneg _) (by positivity))).trans ?_
    exact le_of_eq (by ring)

theorem trans {f' : ℝ → ℂ} (hf : Box R B f) (h : ∀ x, f x = f' x) :
    Box R B f' := funext h ▸ hf

end Box

theorem continuous_of_boxes {f : ℝ → ℂ} {B : ℕ → ℝ}
    (h : ∀ R : ℕ, Box R (B R) f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  have hlt := abs_lt.mp hn
  exact ((h n).continuousOn x ⟨hlt.1.le, hlt.2.le⟩).continuousAt (Icc_mem_nhds hlt.1 hlt.2)

theorem exp_le_three_pow (R : ℕ) {x : ℝ} (hx : x ≤ R) : Real.exp x ≤ (3 : ℝ)^R := by
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [← mul_one (R : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

theorem exp_box (R : ℕ) : Box R ((3 : ℝ)^R) (fun x => (Real.exp x : ℂ)) := by
  refine ⟨by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_le_three_pow R hx.2
  · rw [← Complex.ofReal_sub, Complex.norm_real, ← Real.norm_eq_abs (x-y)]
    refine (convex_Icc (-(R : ℝ)) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) ?_ hy hx
    intro t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_le_three_pow R ht.2

theorem power_box (R k : ℕ) :
    Box R (((k+1)*(R+1)^k : ℕ) : ℝ) (fun x => (x : ℂ)^k) := by
  have h : ∀ x ∈ Icc (-(R : ℝ)) R, ‖(x : ℂ)‖ ≤ (R : ℝ) + 1 := by
    intro x hx
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr hx).trans (by simp)
  push_cast
  refine ⟨by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h x hx) k).trans
      (le_mul_of_one_le_left (by positivity) (by simp))
  · refine (A3.Approx.error_pow (by simp) (h x hx) (h y hy) k).trans ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    simp

end EffectiveBSD.B3
