/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
The central comparison argument adapts the positive-half-plane identity theorem
from Deicyde/diophantine-z-q, ZInQKernel/Contrib/HeckeFE/Basic.lean at
498e451f0c602c018d511593813d702197048412, Apache-2.0. We recover the actual value.
-/
import A1.OAI

open Complex Real Set Filter
open ZInQ ZInQ.Literature ZInQ.Contrib.HeckeFE ZInQ.Contrib.HeckeAll
open OAI.NumberTheory.EllipticRank

namespace EffectiveBSD.A3

/-- The completed shifted theta series evaluates the center up to the known factor M. -/
theorem scaled_twisted (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ)
    (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (step1 : ∀ s : ℂ, 3 / 2 < s.re → F s = twistedL M c s) :
    (M : ℂ) * F 1 = (π : ℂ) * lambdaC M c 1 := by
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
  have hm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [Complex.Gamma_one, mul_one, Complex.cpow_neg, Complex.cpow_one, Complex.cpow_neg,
    Complex.cpow_one, Complex.ofReal_pow, Complex.ofReal_natCast] at h
  field_simp at h
  linear_combination h

def oddBase (d : ℕ) : ℕ := if d % 2 = 0 then d / 2 else d

noncomputable def localU (d : ℕ) : ZMod 4 × ZMod 4 → ℂ :=
  if d % 2 = 0 then evenUnitOf else unitOf

theorem oddBase_sq {d : ℕ} (hd : Squarefree d) : Squarefree (oddBase d) := by
  unfold oddBase
  split_ifs with he
  · exact hd.squarefree_of_dvd ⟨2, by omega⟩
  · exact hd

theorem oddBase_odd {d : ℕ} (hd : Squarefree d) : Odd (oddBase d) := by
  rw [Nat.odd_iff]
  unfold oddBase
  split_ifs with he
  · have hn : ¬ 4 ∣ d := fun hh => by
      have h := hd 2 (show 2*2 ∣ d from hh)
      exact absurd (Nat.isUnit_iff.mp h) (by norm_num)
    omega
  · omega

theorem weighted {d : ℕ} (hsq : Squarefree d) {n : ℕ} {q : ℤ × ℤ}
    (hq : q ∈ normFiber n) :
    (jacobiSym (q.1 ^ 2 + q.2 ^ 2) (oddBase d) : ℂ) *
        localU d ((q.1 : ZMod 4), (q.2 : ZMod 4)) =
      (jacobiSym d n : ℂ) * unitOf ((q.1 : ZMod 4), (q.2 : ZMod 4)) := by
  have h := weighted_jacobi (oddBase_odd hsq) hq
  unfold localU
  split_ifs with he
  · have hx : 2 * oddBase d = d := by simp only [oddBase, he, ↓reduceIte]; omega
    rw [hx] at h
    exact h.2
  · simpa only [oddBase, he, ↓reduceIte] using h.1

noncomputable def character (d : ℕ) (x : ZMod (4 * oddBase d) × ZMod (4 * oddBase d)) : ℂ :=
  (1 / 4) * cdCharU (localU d) (oddBase d) x

/-- No root-number hypothesis enters this central formula. -/
theorem scaled_center {d : ℕ} (hsq : Squarefree d) {F : ℂ → ℂ}
    (hFO : IsLFunction (shortCurve (-(d : ℚ) ^ 2)) F) :
    ((4 * oddBase d : ℕ) : ℂ) * F 1 =
      (π : ℂ) * lambdaC (4 * oddBase d) (character d) 1 := by
  have hF := (CM.isLFunction_iff hsq).mp hFO
  have : NeZero (oddBase d) := ⟨(oddBase_sq hsq).ne_zero⟩
  have : NeZero (4 * oddBase d) := ⟨by have := NeZero.ne (oddBase d); omega⟩
  refine scaled_twisted (4 * oddBase d) _ F hF.1 (fun s hs => ?_)
  rw [hF.2 s hs, LSeries_cd_eq' hsq s]
  refine LSeries_eq_twistedL _ (character d) _ (fun n hn => ?_) hs
  rw [cdCoeff_twist d hn, CM.deuring_one n hn, heckeCoeff, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [character, cdCharU_intCast, weighted hsq hq, jacobiSym.one_right]
  push_cast
  ring

end EffectiveBSD.A3
