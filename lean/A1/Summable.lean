/-
Adapted from Deicyde/diophantine-z-q, ZInQKernel/Contrib/HeckeFE/Basic.lean
at 498e451f0c602c018d511593813d702197048412, Apache-2.0, see LICENSE.
Strengthened norm grouping to retain summability information for Euler products.
-/
import A1.GaussLink
import A1.Twist
import Mathlib.NumberTheory.EulerProduct.Basic

open ZInQ ZInQ.Literature ZInQ.Contrib.HeckeFE ZInQ.Contrib.HeckeAll
open Complex

namespace EffectiveBSD.CM

theorem LSeriesSummable_twistedL (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ) (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, n ≠ 0 →
      a n = ∑ p ∈ normFiber n, c ((p.1 : ZMod M), (p.2 : ZMod M)) * gz 0 0 p)
    {s : ℂ} (hs : 3 / 2 < s.re) : LSeriesSummable a s := by
  set T := fun p : ℤ × ℤ => c ((p.1 : ZMod M), (p.2 : ZMod M)) * gz 0 0 p / (gq 0 0 p : ℂ) ^ s
  have hT : HasSum T (twistedL M c s) := (summable_twisted M c hs).hasSum
  set g : ℤ × ℤ → ℕ := fun p => (p.1 ^ 2 + p.2 ^ 2).toNat
  have hfib := hT.tsum_fiberwise g
  rw [LSeriesSummable]
  refine HasSum.summable (hfib.congr_fun fun n => ?_)
  symm
  have hset : g ⁻¹' {n} = ↑(normFiber n) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, mem_normFiber, g]
    have : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
    omega
  rw [hset, Finset.tsum_subtype' (normFiber n) T, LSeries.term_def]
  have hq : ∀ p ∈ normFiber n, (gq 0 0 p : ℂ) = (n : ℂ) := by
    intro p hp
    have h := mem_normFiber.mp hp
    have : gq 0 0 p = (n : ℝ) := by
      simp only [gq, add_zero]; exact_mod_cast h
    rw [this]; push_cast; rfl
  split_ifs with hn
  · subst hn
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := mem_normFiber.mp hp
    push_cast at h
    have h1 : p.1 = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
    have h2 : p.2 = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
    simp [T, gz, h1, h2]
  · rw [ha n hn, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [T, hq p hp]

noncomputable def coeffs (E : WeierstrassCurve ℚ) : ℕ → ℂ := fun n => (E.LFunction n : ℂ)

/-- Absolute convergence in precisely the half-plane in the OAI statement. -/
theorem summable_cd {d : ℕ} (hsq : Squarefree d) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (coeffs (shortCurve (-(d : ℚ) ^ 2))) s := by
  have : NeZero d := ⟨hsq.ne_zero⟩
  have : NeZero (4 * d) := ⟨by have := NeZero.ne d; omega⟩
  have hD1 : DeuringCd 1 :=
    deuringCd_of_gaussPointCount (by norm_num) squarefree_one ZInQ.Contrib.GaussFE.gaussPointCount
  refine LSeriesSummable_twistedL (4 * d) (twChar d) _ (fun n hn => ?_) hs
  have hcoeff : coeffs (shortCurve (-(d : ℚ) ^ 2)) n = (cdCoeff d n : ℂ) := by
    simp only [coeffs, cdCoeff, hn, ↓reduceIte, LFunction_cd_apply' hsq hn]
  rw [hcoeff, cdCoeff_twist d hn, hD1 n hn, heckeCoeff, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [twChar_intCast hq, jacobiSym.one_right]
  push_cast
  ring

/-- The usual product over the prime-power subseries. -/
theorem hasProd_subseries {E : WeierstrassCurve ℚ} {s : ℂ}
    (hs : LSeriesSummable (coeffs E) s) :
    HasProd (fun p : Nat.Primes => ∑' k : ℕ, LSeries.term (coeffs E) s ((p : ℕ) ^ k))
      (E.LSeries s) := by
  have hf := isMultiplicative_LFunction E
  have hzero : coeffs E 0 = 0 := by simp [coeffs]
  have hunit : LSeries.term (coeffs E) s 1 = 1 := by
    rw [LSeries.term_def₀ hzero, coeffs, hf.map_one]
    simp
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n →
      LSeries.term (coeffs E) s (m * n) =
        LSeries.term (coeffs E) s m * LSeries.term (coeffs E) s n := by
    intro m n hmn
    simp only [LSeries.term_def₀ hzero, coeffs, hf.map_mul_of_coprime hmn, Int.cast_mul,
      Nat.cast_mul, natCast_mul_natCast_cpow]
    ring
  exact EulerProduct.eulerProduct_hasProd hunit hmul (summable_norm_iff.mpr hs) rfl

end EffectiveBSD.CM
