/-
Applied CM character calculations for the congruent-number family.
-/
import A1.Weights
import A1.GaussLink
import A1.Twist
import A1.Eigen

open ZInQ ZInQ.Literature ZInQ.Contrib.HeckeFE ZInQ.Contrib.HeckeAll
open Complex

namespace EffectiveBSD.CM

/-- Coefficients of the norm expansion of the base curve. -/
theorem deuring_one : DeuringCd 1 :=
  deuringCd_of_gaussPointCount (by norm_num) squarefree_one ZInQ.Contrib.GaussFE.gaussPointCount

/-- A single character argument covers the odd case and the increased 2-part. -/
theorem central_of_weights {d e : ℕ} [NeZero e] (hsq : Squarefree d)
    (U : ZMod 4 × ZMod 4 → ℂ)
    (weight : ∀ {n : ℕ} {q : ℤ × ℤ}, q ∈ normFiber n →
      (jacobiSym (q.1 ^ 2 + q.2 ^ 2) e : ℂ) * U ((q.1 : ZMod 4), (q.2 : ZMod 4)) =
        (jacobiSym d n : ℂ) * unitOf ((q.1 : ZMod 4), (q.2 : ZMod 4)))
    (hz : lambdaC (4 * e) (fun x => (1 / 4) * cdCharU U e x) 1 = 0)
    {F : ℂ → ℂ} (hF : IsLContinuation (shortCurve (-(d : ℚ) ^ 2)) F) : F 1 = 0 := by
  have : NeZero (4 * e) := ⟨by have := NeZero.ne e; omega⟩
  refine central_of_twisted (4 * e) _ F hF.1 (fun s hs => ?_) hz
  rw [hF.2 s hs, LSeries_cd_eq' hsq s]
  refine LSeries_eq_twistedL (4 * e) _ _ (fun n hn => ?_) hs
  rw [cdCoeff_twist d hn, deuring_one n hn, heckeCoeff, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [cdCharU_intCast, weight hq, jacobiSym.one_right]
  push_cast
  ring

/-- Odd squarefree d ≡ 7 mod 8. -/
theorem central_seven {d : ℕ} (hd : d % 8 = 7) (hsq : Squarefree d)
    {F : ℂ → ℂ} (hF : IsLContinuation (shortCurve (-(d : ℚ) ^ 2)) F) : F 1 = 0 := by
  have : NeZero d := ⟨hsq.ne_zero⟩
  have : NeZero (4 * d) := ⟨by omega⟩
  refine central_of_weights (e := d) hsq unitOf
    (fun hq => (weighted_jacobi (Nat.odd_iff.mpr (by omega)) hq).1) ?_ hF
  apply lambdaC_one_rotated
  have h := fourierRel_const_mul (cdFourier_seven hd hsq) (1 / 4)
  push_cast
  exact h

/-- Even squarefree d = 2e, with e ≡ 3 mod 4. -/
theorem central_six {e : ℕ} (he : e % 4 = 3) (hsq : Squarefree (2 * e))
    {F : ℂ → ℂ} (hF : IsLContinuation (shortCurve (-((2 * e : ℕ) : ℚ) ^ 2)) F) :
    F 1 = 0 := by
  have hs : Squarefree e := (Nat.squarefree_mul_iff.mp hsq).2.2
  have : NeZero e := ⟨hs.ne_zero⟩
  have : NeZero (4 * e) := ⟨by omega⟩
  refine central_of_weights (e := e) hsq evenUnitOf
    (fun hq => (weighted_jacobi (Nat.odd_iff.mpr (by omega)) hq).2) ?_ hF
  apply lambdaC_one_eigen
  exact eigenFourier_const_mul (cdFourier_even he hs) (1 / 4)

/-- Central vanishing for every entire continuation of the Mathlib Dirichlet series. -/
theorem central_vanishing {d : ℕ} (hd : d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7)
    (hsq : Squarefree d) {F : ℂ → ℂ}
    (hF : IsLContinuation (shortCurve (-(d : ℚ) ^ 2)) F) : F 1 = 0 := by
  rcases hd with h5 | h6 | h7
  · exact rootNumberVanishing_of_functionalEquation ZInQ.Contrib.functionalEquation5
      d h5 hsq F hF
  · obtain ⟨e, rfl, he⟩ : ∃ e : ℕ, d = 2 * e ∧ e % 4 = 3 := ⟨d / 2, by omega, by omega⟩
    exact central_six he hsq hF
  · exact central_seven h7 hsq hF

/-- Existence as well as the central zero, with no hypothesis about continuation. -/
theorem exists_central_zero {d : ℕ} (hd : d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7)
    (hsq : Squarefree d) :
    ∃ F : ℂ → ℂ, IsLContinuation (shortCurve (-(d : ℚ) ^ 2)) F ∧ F 1 = 0 := by
  obtain ⟨F,hF⟩ := isLContinuation_of_squarefree ZInQ.Contrib.GaussFE.gaussPointCount hsq
  exact ⟨F,hF,central_vanishing hd hsq hF⟩

end EffectiveBSD.CM
