/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.IntegralLift
import EffectiveBSD.GoodEuler.FiniteTrace
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The local polynomial at every prime of good integral reduction

The comparison uses the minimal model of Mathlib's local polynomial.
The input equation may be nonminimal over the rationals.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open WeierstrassCurve RationalPoints OAI.NumberTheory.RankCircuits.HW

/-- Comparison over a DVR, without a residue-characteristic restriction. -/
theorem good_card {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve R) [W.IsElliptic] (E : WeierstrassCurve K)
    (c : VariableChange K) (h : c • E = W.map (algebraMap R K)) :
    HasGoodReduction R (E.minimal R) ∧
    Nat.card ((E.minimal R).reduction R).toAffine.Point =
      Nat.card (W.map (IsLocalRing.residue R)).toAffine.Point := by
  let M := E.minimal R
  let d := c * (E.exists_isMinimal R).choose⁻¹
  have he : d • M = W.map (algebraMap R K) := by
    unfold d M minimal
    rw [mul_smul, inv_smul_smul, h]
  have hg := VC.good_of_iso W M d he
  let V := M.integralModel R
  have hv : V.map (algebraMap R K) = M := M.baseChange_integralModel_eq R
  have hV : V.IsElliptic := by
    have he' := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    rw [isElliptic_iff, reduction, map_Δ, isUnit_iff_ne_zero] at he'
    rw [isElliptic_iff, ← IsLocalRing.notMem_maximalIdeal,
      ← IsLocalRing.residue_eq_zero_iff]
    exact he'
  obtain ⟨C, _, hC⟩ := integral_change V W d (by rw [hv, he])
  refine ⟨hg, ?_⟩
  let ρ := IsLocalRing.residue R
  change Nat.card (V.map ρ).toAffine.Point = Nat.card (W.map ρ).toAffine.Point
  rw [← hC, ← map_variableChange]
  exact (Nat.card_congr
    (Equiv.ofBijective _ (VC.bij_point (V.map ρ) (C.map ρ)))).symm

theorem unit_at_good {c : ZModel} {p : ℕ} [Fact p.Prime] (h : excluded c p = false) :
    IsUnit ((integerCurve c).Δ : PadicInt p) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
  intro he
  have hz := congrArg PadicInt.residueField he
  rw [map_intCast, map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← excluded_iff] at hz
  simp [h] at hz

open Polynomial in
theorem localPolynomial_of_integer {c : ZModel} {p : ℕ} [Fact p.Prime]
    (h : excluded c p = false) (E : WeierstrassCurve ℚ)
    (d : VariableChange ℚ) (hd : d • E = (integerCurve c).map (Int.castRingHom ℚ)) :
    (E.baseChange (Padic p)).localPolynomial (PadicInt p) =
      1 - C (ZCode.val (traceCode c p)) * X + C (p : ℤ) * X ^ 2 := by
  let W := (integerCurve c).map (Int.castRingHom (PadicInt p))
  have hW : W.IsElliptic := by
    simpa [W, isElliptic_iff] using unit_at_good h
  have he : d.map (algebraMap ℚ (Padic p)) • E.baseChange (Padic p) =
      W.map (algebraMap (PadicInt p) (Padic p)) := by
    rw [baseChange, map_variableChange, hd, WeierstrassCurve.map_map]
    unfold W
    rw [WeierstrassCurve.map_map, Subsingleton.elim (RingHom.comp _ _) (RingHom.comp _ _)]
  obtain ⟨hg, hc⟩ := good_card W (E.baseChange (Padic p)) _ he
  have hq : Nat.card (IsLocalRing.ResidueField (PadicInt p)) = p :=
    (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)
  rw [WeierstrassCurve.localPolynomial, ite_eq_left hg, hq, hc,
    VC.point_card_congr PadicInt.residueField, traceCode_eq h]
  unfold W reducedCurve
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map,
    Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom _)]

open Polynomial in
theorem localPolynomial_good {m : Model} {p : ℕ} [Fact p.Prime]
    (h : excluded (integralize m) p = false) :
    ((curve m).baseChange (Padic p)).localPolynomial (PadicInt p) =
      1 - C (ZCode.val (traceCode (integralize m) p)) * X + C (p : ℤ) * X ^ 2 :=
  localPolynomial_of_integer h (curve m) (scalingChange m) (integralize_eq m)

end EffectiveBSD.GoodEuler
