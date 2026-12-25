/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.GoodReduction

/-!
# Integral semistability certificates

For an integral equation with unit c₄, the minimal model cannot have
additive reduction. This argument includes primes two and three.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open WeierstrassCurve RationalPoints
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

theorem not_additive_of_unit_c₄ {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve R) (hw : IsUnit W.c₄) (E : WeierstrassCurve K) [E.IsElliptic]
    (c : VariableChange K) (h : c • E = W.map (algebraMap R K)) :
    ¬ HasAdditiveReduction R (E.minimal R) := by
  let M := E.minimal R
  have _ : M.IsElliptic := by unfold M minimal; infer_instance
  let d := c * (E.exists_isMinimal R).choose⁻¹
  let v := valuation K (maximalIdeal R)
  have he : d • M = W.map (algebraMap R K) := by
    unfold d M minimal
    rw [mul_smul, inv_smul_smul, h]
  have hint : WeierstrassCurve.IsIntegral R (d • M) := ⟨W, he⟩
  have hmax : v (d • M).Δ ≤ v M.Δ := by
    have hm := IsMinimal.val_Δ_maximal.2 hint
    simp only [one_smul] at hm
    change (valuation_Δ_aux R M).val ≤ (valuation_Δ_aux R (d • M)).val →
        (valuation_Δ_aux R (d • M)).val ≤ (valuation_Δ_aux R M).val at hm
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at hm
    exact (le_total _ _).elim id hm
  have hc : v (d • M).c₄ = 1 := by
    rw [he, map_c₄]
    exact (valuation_eq_one_iff_notMem (K := K) (maximalIdeal R)).mpr
      (IsLocalRing.notMem_maximalIdeal.mpr hw)
  have hx : v (d • M).c₄ ^ 3 * v M.Δ = v (d • M).Δ * (v M.c₄)^3 := by
    simp only [variableChange_c₄, variableChange_Δ, map_mul, map_pow, mul_pow, ← pow_mul]
    rw [show 4*3 = 12 by rfl]
    rw [mul_right_comm]
  rw [hc, one_pow, one_mul] at hx
  have hd : 0 < v (d • M).Δ := WithZero.pos_iff_ne_zero.mpr
    (v.ne_zero_of_isUnit _ (d • M).isUnit_Δ)
  intro ha
  have hlt : (v M.c₄)^3 < 1 := pow_lt_one₀ zero_le ha.additiveReduction (by decide)
  exact hmax.not_gt (hx.trans_lt (mul_lt_of_lt_one_right hd hlt))

theorem not_additive_of_c₄ {m : Model} [(curve m).IsElliptic] {p : ℕ} [Fact p.Prime]
    (h : ¬ (p : ℤ) ∣ (integerCurve (integralize m)).c₄) :
    ¬ HasAdditiveReduction (PadicInt p)
      (((curve m).baseChange (Padic p)).minimal (PadicInt p)) := by
  let W := (integerCurve (integralize m)).map (Int.castRingHom (PadicInt p))
  have hW : IsUnit W.c₄ := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    intro he
    have hz := congrArg PadicInt.residueField he
    rw [show W.c₄ = ((integerCurve (integralize m)).c₄ : PadicInt p) by simp [W],
      map_intCast, map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    exact h hz
  have _ : ((curve m).baseChange (Padic p)).IsElliptic := by
    rw [baseChange]
    infer_instance
  apply not_additive_of_unit_c₄ W hW _ ((scalingChange m).map (algebraMap ℚ (Padic p)))
  rw [baseChange, map_variableChange, integralize_eq, WeierstrassCurve.map_map]
  unfold W
  rw [WeierstrassCurve.map_map, Subsingleton.elim (RingHom.comp _ _) (RingHom.comp _ _)]

end EffectiveBSD.GoodEuler
