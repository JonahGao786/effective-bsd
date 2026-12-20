/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Splitting each theta Mellin integral at 1 gives two rapidly converging
lattice series. The tails are bounded independently of the phase.
-/
import A3.Decay
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open ZInQ.Contrib.HeckeFE
open Real Set MeasureTheory
open scoped Pointwise

namespace EffectiveBSD.A3

theorem lower_eq_dual (a b : UnitAddCircle) :
    (∫ t : ℝ in Ioo 0 1, gaussTheta a b t) =
      ∫ t : ℝ in Ioi 1, gaussThetaDual a b t := by
  have him : (fun x : ℝ => x⁻¹) '' Ioi 1 = Ioo 0 1 := by
    rw [image_inv_eq_inv, inv_Ioi₀ (by norm_num : (0 : ℝ) < 1), inv_one]
  have hd : ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun t : ℝ => t⁻¹)
      (-(x ^ 2)⁻¹) (Ioi 1) x := by
    intro x hx
    exact (hasDerivAt_inv (zero_lt_one.trans (mem_Ioi.mp hx)).ne').hasDerivWithinAt
  have hi : InjOn (fun x : ℝ => x⁻¹) (Ioi (1 : ℝ)) := inv_injective.injOn
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := zero_lt_one.trans (mem_Ioi.mp hx)
  rw [← one_div x, gaussTheta_one_div a b hx0, Real.rpow_two, abs_neg,
    abs_of_pos (by positivity), Complex.real_smul, Complex.ofReal_inv,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast pow_ne_zero 2 hx0.ne'), one_mul]

theorem gaussLambda_split (a b : UnitAddCircle) :
    gaussLambda a b 1 = (∫ t : ℝ in Ioi 1, gaussTheta a b t) +
      ∫ t : ℝ in Ioi 1, gaussThetaDual a b t := by
  have hint : IntegrableOn (gaussTheta a b) (Ioi 0) := by
    simpa only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul] using
      mellinConvergent_gaussTheta a b 1
  have ht := hint.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  simp only [gaussLambda, mellin, sub_self, Complex.cpow_zero, one_smul]
  rw [← intervalIntegral.integral_interval_add_Ioi hint ht,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
    lower_eq_dual, add_comm]

noncomputable def kernel (a b : ℝ) (φ : Lattice → ℂ) (p : Lattice) (t : ℝ) : ℂ :=
  φ p * gz a b p * (Real.exp (-π * gq a b p * t) : ℂ)

theorem gz_zero_of_gq_zero {a b : ℝ} {p : Lattice} (h : gq a b p = 0) : gz a b p = 0 := by
  rw [gq_eq_norm_sq] at h
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)

theorem kernel_integrable (a b : ℝ) (φ : Lattice → ℂ) (p : Lattice) :
    IntegrableOn (kernel a b φ p) (Ioi 1) := by
  by_cases h : gq a b p = 0
  · rw [show kernel a b φ p = fun _ => (0 : ℂ) by
      funext t
      simp [kernel, gz_zero_of_gq_zero h]]
    exact integrableOn_zero
  have hn : -π * gq a b p < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) (lt_of_le_of_ne (gq_nonneg _ _ _) (Ne.symm h))
  have hi : Integrable (fun t => Real.exp (-π * gq a b p * t)) (volume.restrict (Ioi 1)) :=
    integrableOn_exp_mul_Ioi hn 1
  exact hi.ofReal.const_mul _

theorem integral_kernel (a b : ℝ) (φ : Lattice → ℂ) (p : Lattice) :
    (π : ℂ) * (∫ t in Ioi 1, kernel a b φ p t) = φ p * radial a b p := by
  by_cases h : gq a b p = 0
  · simp [kernel, radial, gz_zero_of_gq_zero h]
  have hn : -π * gq a b p < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) (lt_of_le_of_ne (gq_nonneg _ _ _) (Ne.symm h))
  unfold kernel radial
  rw [integral_const_mul, integral_complex_ofReal, integral_exp_mul_Ioi hn 1, mul_one]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hq : (gq a b p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  push_cast
  field_simp

theorem integral_norm_kernel (a b : ℝ) (φ : Lattice → ℂ) (p : Lattice) :
    (∫ t in Ioi 1, ‖kernel a b φ p t‖) = ‖∫ t in Ioi 1, kernel a b φ p t‖ := by
  unfold kernel
  have hpos : 0 ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-π * gq a b p * t) :=
    integral_nonneg (fun t => (Real.exp_pos _).le)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [integral_const_mul, integral_const_mul, integral_complex_ofReal, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]

theorem upper_series (a b : ℝ) (φ : Lattice → ℂ) (hφ : ∀ p, ‖φ p‖ = 1)
    (hR : Summable (fun p => ‖radial a b p‖))
    (F : ℝ → ℂ) (hF : ∀ t : ℝ, 0 < t → HasSum (fun p => kernel a b φ p t) (F t)) :
    (π : ℂ) * (∫ t in Ioi 1, F t) = ∑' p, φ p * radial a b p := by
  have hsum : Summable (fun p => ∫ t in Ioi 1, ‖kernel a b φ p t‖) := by
    refine (hR.div_const π).congr (fun p => ?_)
    rw [integral_norm_kernel]
    have h := congrArg norm (integral_kernel a b φ p)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos,
      hφ, one_mul] at h
    exact (div_eq_iff pi_ne_zero).mpr (h.symm.trans (mul_comm _ _))
  have ht : ∑' p, (∫ t in Ioi 1, kernel a b φ p t) = ∫ t in Ioi 1, F t := by
    rw [integral_tsum_of_summable_integral_norm (kernel_integrable a b φ) hsum]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht =>
      (hF t (zero_lt_one.trans (mem_Ioi.mp ht))).tsum_eq)
  rw [← ht, ← tsum_mul_left]
  exact tsum_congr (integral_kernel a b φ)

theorem radial_summable (m i j : ℕ) :
    Summable (fun p => ‖radial (shift m i) (shift m j) p‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (radial_decay m i j)
    (summable_weight_sq.mul_left _)

/-- The central value for one shifted block, with its universal factor π included. -/
theorem gaussLambda_central (m i j : ℕ) :
    (π : ℂ) * gaussLambda (shift m i) (shift m j) 1 =
      (∑' p, radial (shift m i) (shift m j) p) +
      ∑' p, dualTerm (shift m i) (shift m j) p := by
  set a := shift m i
  set b := shift m j
  rw [gaussLambda_split, mul_add]
  congr 1
  · have h := upper_series a b (fun _ => 1) (fun _ => norm_one)
      (radial_summable m i j) (gaussTheta a b) (fun t ht => by
        simpa only [kernel, one_mul] using hasSum_gaussTheta a b ht)
    simpa only [one_mul] using h
  · have hR : Summable (fun p => ‖radial 0 0 p‖) := by simpa using radial_summable 0 0 0
    refine upper_series 0 0 (fun p => -Complex.I * ech a b p)
      (fun p => by simp [norm_ech]) hR (gaussThetaDual a b) ?_
    intro t ht
    refine (hasSum_gaussThetaDual a b ht).congr_fun (fun p => ?_)
    unfold kernel
    ring

end EffectiveBSD.A3
