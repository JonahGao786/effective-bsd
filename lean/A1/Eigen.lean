/-
Adapted from Deicyde/diophantine-z-q, ZInQKernel/Contrib/HeckeFE/Basic.lean
at 498e451f0c602c018d511593813d702197048412, Apache-2.0, see LICENSE.
Added the unrotated eigenrelation and both central vanishing lemmas.
-/
import A1.Dual

open Complex Real Set Filter Asymptotics HurwitzZeta

namespace ZInQ.Contrib.HeckeFE

/-- The Fourier relation with no index change. -/
def EigenFourier (M : ℕ) (c : ZMod M × ZMod M → ℂ) (κ : ℂ) : Prop :=
  ∀ ν : ℤ × ℤ, fourierHat M c ν = κ * c ((ν.1 : ZMod M), (ν.2 : ZMod M))

theorem eigenFourier_const_mul {M : ℕ} {c : ZMod M × ZMod M → ℂ} {κ : ℂ}
    (h : EigenFourier M c κ) (r : ℂ) : EigenFourier M (fun x => r * c x) κ := by
  intro ν
  have hh : fourierHat M (fun x => r * c x) ν = r * fourierHat M c ν := by
    rw [fourierHat, fourierHat, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hh, h]
  ring

theorem eigen_tsum_eq (M : ℕ) (c : ZMod M × ZMod M → ℂ) {κ : ℂ}
    (hF : EigenFourier M c κ) (s : ℂ) :
    ∑' p : ℤ × ℤ, fourierHat M c p * gz 0 0 p / (gq 0 0 p : ℂ) ^ s =
    κ * twistedL M c s := by
  rw [twistedL, ← tsum_mul_left]
  exact tsum_congr fun p => by rw [hF]; ring

theorem lambdaC_two_sub_eigen (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ) {κ : ℂ}
    (hF : EigenFourier M c κ) (s : ℂ) :
    lambdaC M c (2 - s) = -I * κ * (M : ℂ) *
      (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * lambdaC M c s := by
  have hM2 : (((M : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have : NeZero (((M : ℝ) ^ 2 : ℝ) : ℂ) := ⟨hM2⟩
  have hdiff1 : Differentiable ℂ (fun s => lambdaC M c (2 - s)) :=
    (differentiable_lambdaC M c).comp ((differentiable_const _).sub differentiable_id)
  have hdiff2 : Differentiable ℂ (fun s => -I * κ * (M : ℂ) *
      (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * lambdaC M c s) := by
    refine (Differentiable.const_mul ?_ _).mul (differentiable_lambdaC M c)
    exact (differentiable_const_cpow_of_neZero _).comp differentiable_id.neg
  -- agreement on `Re s > 3/2`
  have hU : {s : ℂ | 3 / 2 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hev : (fun s => lambdaC M c (2 - s)) =ᶠ[nhds (2 : ℂ)] (fun s => -I * κ * (M : ℂ) * (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * lambdaC M c s) := by
    refine Filter.mem_of_superset hU fun s hs' => ?_
    have hs : 3 / 2 < s.re := hs'
    have h1 : lambdaC M c (2 - s) = ∑ j : Fin M × Fin M,
        c (((j.1 : ℤ) : ZMod M), ((j.2 : ℤ) : ZMod M)) *
          gaussLambdaDual (((j.1 : ℕ) : ℝ) / (M : ℝ)) (((j.2 : ℕ) : ℝ) / (M : ℝ)) s := by
      rw [lambdaC]
      exact Finset.sum_congr rfl fun j _ => by rw [gaussLambda_two_sub]
    show lambdaC M c (2 - s) = _
    rw [h1, dual_eq M c hs, eigen_tsum_eq M c hF s]
    have h2 := lambdaC_eq M c hs
    linear_combination (-I * κ) * h2
  have hfa := Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff1
  have hga := Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff2
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga isPreconnected_univ (Set.mem_univ 2) hev
    (Set.mem_univ s)

/-- Central zero for the normalized Fourier scalar in the odd case. -/
theorem lambdaC_one_rotated (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ)
    (hF : FourierRel M c (-((M : ℂ) * (1 + I)))) : lambdaC M c 1 = 0 := by
  have hm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h := lambdaC_two_sub M c hF 1
  have hκ : -I * (-((M : ℂ) * (1 + I))) * (1 + I) = -2 * M := by
    linear_combination ((M : ℂ) * I + 2 * M) * I_sq
  rw [hκ, show (2 : ℂ) - 1 = 1 by norm_num, cpow_neg, cpow_one, cpow_neg, cpow_one,
    ofReal_pow, ofReal_natCast] at h
  have hz : lambdaC M c 1 = -lambdaC M c 1 := by
    refine h.trans ?_
    field_simp
  linear_combination hz / 2

/-- Central zero for the normalized Fourier scalar in the even case. -/
theorem lambdaC_one_eigen (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ)
    (hF : EigenFourier M c (-((M : ℂ) * I))) : lambdaC M c 1 = 0 := by
  have hm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h := lambdaC_two_sub_eigen M c hF 1
  have hκ : -I * (-((M : ℂ) * I)) = -(M : ℂ) := by
    linear_combination (M : ℂ) * I_sq
  rw [hκ, show (2 : ℂ) - 1 = 1 by norm_num, cpow_neg, cpow_one,
    ofReal_pow, ofReal_natCast] at h
  have hz : lambdaC M c 1 = -lambdaC M c 1 := by
    refine h.trans ?_
    field_simp
  linear_combination hz / 2

/-- Transfer a central zero of the completed lattice series to an entire function. -/
theorem central_of_twisted (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ)
    (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (step1 : ∀ s : ℂ, 3 / 2 < s.re → F s = twistedL M c s)
    (hc : lambdaC M c 1 = 0) : F 1 = 0 := by
  have hM2 : (((M : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have : NeZero (((M : ℝ) ^ 2 : ℝ) : ℂ) := ⟨hM2⟩
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have : NeZero (π : ℂ) := ⟨hpi⟩
  set U : Set ℂ := {s : ℂ | 0 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hGam : ∀ s ∈ U, DifferentiableAt ℂ Complex.Gamma s := fun s hs =>
    Complex.differentiableAt_Gamma s fun m hm => by
      have : s.re = -(m : ℝ) := by rw [hm]; simp
      have h0 : (0 : ℝ) < s.re := hs
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  have step2 : ∀ s ∈ U, (π : ℂ) ^ (-s) * Complex.Gamma s * F s =
      (M : ℂ) * (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * lambdaC M c s := by
    have hf : AnalyticOnNhd ℂ (fun s => (π : ℂ) ^ (-s) * Complex.Gamma s * F s) U := by
      refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hUo
      exact ((((differentiable_const_cpow_of_neZero (π : ℂ)).comp differentiable_id.neg) s).mul
        (hGam s hs) |>.mul (hF s)).differentiableWithinAt
    have hg : AnalyticOnNhd ℂ (fun s => (M : ℂ) * (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) *
        lambdaC M c s) U := by
      refine DifferentiableOn.analyticOnNhd (fun s _ => ?_) hUo
      exact (((((differentiable_const_cpow_of_neZero _).comp differentiable_id.neg).const_mul
        _).mul (differentiable_lambdaC M c)) s).differentiableWithinAt
    have hU2 : {s : ℂ | 3 / 2 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    have hev : (fun s => (π : ℂ) ^ (-s) * Complex.Gamma s * F s) =ᶠ[nhds (2 : ℂ)]
        (fun s => (M : ℂ) * (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * lambdaC M c s) := by
      refine Filter.mem_of_superset hU2 fun s hs' => ?_
      have hs : 3 / 2 < s.re := hs'
      show (π : ℂ) ^ (-s) * Complex.Gamma s * F s = _
      rw [step1 s hs, lambdaC_eq M c hs]
    exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 0).isPreconnected
      (show (2 : ℂ) ∈ U by simp [U]) hev

  have h := step2 1 (by simp [U])
  rw [hc, mul_zero, Complex.Gamma_one, mul_one] at h
  exact (mul_eq_zero.mp h).resolve_left
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num) |>.mpr hpi)

end ZInQ.Contrib.HeckeFE
