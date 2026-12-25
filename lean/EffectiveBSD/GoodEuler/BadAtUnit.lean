/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.LevelProfile

/-!
# A nonunit discriminant and unit c₄ force a bad Euler factor

Together with the exclusion of additive reduction, this identifies the
prime support of the modular level for raw semistable presentations.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open WeierstrassCurve RationalPoints Polynomial
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

theorem not_good_of_unit_c₄ {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve R) (hc : IsUnit W.c₄) (hd : ¬ IsUnit W.Δ)
    (E : WeierstrassCurve K) (c : VariableChange K) (h : c • E = W.map (algebraMap R K)) :
    ¬ HasGoodReduction R (E.minimal R) := by
  let M := E.minimal R
  let d := c * (E.exists_isMinimal R).choose⁻¹
  let v := valuation K (maximalIdeal R)
  have he : d • M = W.map (algebraMap R K) := by
    unfold d M minimal
    rw [mul_smul, inv_smul_smul, h]
  have hc' : v (d • M).c₄ = 1 := by
    rw [he, map_c₄]
    exact (valuation_eq_one_iff_notMem (K := K) (maximalIdeal R)).mpr
      (IsLocalRing.notMem_maximalIdeal.mpr hc)
  have hd' : v (d • M).Δ < 1 := by
    rw [he, map_Δ]
    exact (valuation_lt_one_iff_mem _ _).mpr
      (by_contra fun hn => hd (IsLocalRing.notMem_maximalIdeal.mp hn))
  have hM : v M.c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq R M]
    exact valuation_le_one _ _
  have hx : v (d • M).c₄ ^ 3 * v M.Δ = v (d • M).Δ * (v M.c₄)^3 := by
    simp only [variableChange_c₄, variableChange_Δ, map_mul, map_pow, mul_pow, ← pow_mul]
    rw [show 4*3 = 12 by rfl, mul_right_comm]
  rw [hc', one_pow, one_mul] at hx
  have hlt : v M.Δ < 1 := by
    rw [hx]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hM)).trans_lt hd'
  exact fun hg => hlt.ne hg.goodReduction

theorem not_good_of_bad_c₄ {m : Model} {p : ℕ} [Fact p.Prime]
    (hd : p ∣ rawSize m) (hc : ¬ (p : ℤ) ∣ (integerCurve (integralize m)).c₄) :
    ¬ HasGoodReduction (PadicInt p)
      (((curve m).baseChange (Padic p)).minimal (PadicInt p)) := by
  let W := (integerCurve (integralize m)).map (Int.castRingHom (PadicInt p))
  have hW : IsUnit W.c₄ := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    intro he
    have hz := congrArg PadicInt.residueField he
    rw [show W.c₄ = ((integerCurve (integralize m)).c₄ : PadicInt p) by simp [W],
      map_intCast, map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    exact hc hz
  have hD : ¬ IsUnit W.Δ := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, not_not]
    apply PadicInt.residueField.injective
    rw [show W.Δ = ((integerCurve (integralize m)).Δ : PadicInt p) by simp [W],
      map_intCast, map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← excluded_iff, excluded_iff_dvd_rawSize]
    exact hd
  apply not_good_of_unit_c₄ W hW hD _ ((scalingChange m).map (algebraMap ℚ (Padic p)))
  rw [baseChange, map_variableChange, integralize_eq, WeierstrassCurve.map_map]
  unfold W
  rw [WeierstrassCurve.map_map, Subsingleton.elim (RingHom.comp _ _) (RingHom.comp _ _)]

theorem primePolynomial_linear {m : Model} (p : Nat.Primes)
    (hd : p.val ∣ rawSize m) (hc : ¬ (p.val : ℤ) ∣ (integerCurve (integralize m)).c₄) :
    ∃ a : ℤ, primePolynomial (curve m) p = 1 - C a * X := by
  have _ : Fact p.val.Prime := ⟨p.property⟩
  have hbad := not_good_of_bad_c₄ hd hc
  unfold primePolynomial WeierstrassCurve.localPolynomial
  rw [ite_eq_right hbad]
  split
  · exact ⟨1, by simp⟩
  · split
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩

end EffectiveBSD.GoodEuler
