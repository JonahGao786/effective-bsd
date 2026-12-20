/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import OAI.NumberTheory.RankCircuits.Analytic.HW.Reduction
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Integral changes of variables at good reduction

The monic relation for the translation parameter comes from subtracting
the transformation laws of b₆ and b₈. In particular neither 2 nor 3 has
to be invertible. This strengthens the local lifting step used in HW.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open WeierstrassCurve

section

variable {R K : Type*} [CommRing R] [IsIntegrallyClosed R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "ι" => algebraMap R K

open Polynomial in
private theorem quadratic_lift (a b : R) (x : K)
    (h : x^2 = ι a * x + ι b) : ∃ y : R, ι y = x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨X^2 - (C a * X + C b), monic_X_pow_sub ?_, ?_⟩
  · compute_degree!
  · simp [h]

open Polynomial in
private theorem quartic_lift (a b d : R) (x : K)
    (h : x^4 = ι a * x^2 + ι b * x + ι d) : ∃ y : R, ι y = x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨X^4 - (C a * X^2 + C b * X + C d), monic_X_pow_sub ?_, ?_⟩
  · compute_degree!
  · simp [h]

private theorem unit_lift (V W : WeierstrassCurve R) [V.IsElliptic] [W.IsElliptic]
    (c : VariableChange K) (h : c • V.map ι = W.map ι) :
    ∃ u : Rˣ, ι u = c.u := by
  have hd : (c.u : K)^12 * ι W.Δ = ι V.Δ := by
    rw [← map_Δ, ← h, variableChange_Δ, ← mul_assoc, ← mul_pow, Units.mul_inv,
      one_pow, one_mul, map_Δ]
  let v := V.Δ' * W.Δ'⁻¹
  have hv : ι v = (c.u : K)^12 := by
    unfold v
    rw [Units.val_mul, map_mul, coe_Δ', ← hd, mul_assoc, ← map_mul,
      ← W.coe_Δ', Units.mul_inv, map_one, mul_one]
  have hpow : _root_.IsIntegral R ((c.u : K)^12) :=
    IsIntegrallyClosed.isIntegral_iff.mpr ⟨_, hv⟩
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 12) hpow
  have he : u^12 = (v : R) := IsFractionRing.injective R K (by rw [map_pow, hu, hv])
  have hunit : IsUnit u := (isUnit_pow_iff (by decide : 12 ≠ 0)).mp (he.symm ▸ v.isUnit)
  exact ⟨hunit.unit, hu⟩

private theorem r_lift (V W : WeierstrassCurve R) (c : VariableChange K)
    (h : c • V.map ι = W.map ι) (u : Rˣ) (hu : ι u = c.u) :
    ∃ r : R, ι r = c.r := by
  have h₆ : (c.u : K)^6 * ι W.b₆ =
      ι V.b₆ + 2*c.r*ι V.b₄ + c.r^2*ι V.b₂ + 4*c.r^3 := by
    rw [← map_b₆, ← h, variableChange_b₆, ← mul_assoc, ← mul_pow, Units.mul_inv,
      one_pow, one_mul, map_b₆, map_b₄, map_b₂]
  have h₈ : (c.u : K)^8 * ι W.b₈ =
      ι V.b₈ + 3*c.r*ι V.b₆ + 3*c.r^2*ι V.b₄ + c.r^3*ι V.b₂ + 3*c.r^4 := by
    rw [← map_b₈, ← h, variableChange_b₈, ← mul_assoc, ← mul_pow, Units.mul_inv,
      one_pow, one_mul, map_b₈, map_b₆, map_b₄, map_b₂]
  refine quartic_lift V.b₄ ((u : R)^6 * W.b₆ + 2*V.b₆)
    (V.b₈ - (u : R)^8 * W.b₈) c.r ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hu]
  linear_combination h₈ - c.r*h₆

private theorem s_lift (V W : WeierstrassCurve R) (c : VariableChange K)
    (h : c • V.map ι = W.map ι) (u : Rˣ) (hu : ι u = c.u)
    (r : R) (hr : ι r = c.r) : ∃ s : R, ι s = c.s := by
  have h₂ : (c.u : K)^2 * ι W.a₂ = ι V.a₂ - c.s*ι V.a₁ + 3*c.r - c.s^2 := by
    rw [← map_a₂, ← h, variableChange_a₂, ← mul_assoc, ← mul_pow, Units.mul_inv,
      one_pow, one_mul, map_a₂, map_a₁]
  refine quadratic_lift (-V.a₁) (V.a₂ + 3*r - (u : R)^2 * W.a₂) c.s ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, hu, hr]
  linear_combination h₂

private theorem t_lift (V W : WeierstrassCurve R) (c : VariableChange K)
    (h : c • V.map ι = W.map ι) (u : Rˣ) (hu : ι u = c.u)
    (r : R) (hr : ι r = c.r) : ∃ t : R, ι t = c.t := by
  have h₆ : (c.u : K)^6 * ι W.a₆ = ι V.a₆ + c.r * ι V.a₄ + c.r^2 * ι V.a₂ + c.r^3 -
      c.t * ι V.a₃ - c.t^2 - c.r * c.t * ι V.a₁ := by
    rw [← map_a₆, ← h, variableChange_a₆, ← mul_assoc, ← mul_pow, Units.mul_inv,
      one_pow, one_mul, map_a₆, map_a₄, map_a₂, map_a₃, map_a₁]
  refine quadratic_lift (-(V.a₃ + r * V.a₁))
    (V.a₆ + r*V.a₄ + r^2*V.a₂ + r^3 - (u : R)^6 * W.a₆) c.t ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, hu, hr]
  linear_combination h₆

/-- An admissible isomorphism between elliptic equations over an integrally
closed domain descends from the fraction field, in all characteristics. -/
theorem integral_change (V W : WeierstrassCurve R) [V.IsElliptic] [W.IsElliptic]
    (c : VariableChange K) (h : c • V.map ι = W.map ι) :
    ∃ C : VariableChange R, C.map ι = c ∧ C • V = W := by
  obtain ⟨u, hu⟩ := unit_lift V W c h
  obtain ⟨r, hr⟩ := r_lift V W c h u hu
  obtain ⟨s, hs⟩ := s_lift V W c h u hu r hr
  obtain ⟨t, ht⟩ := t_lift V W c h u hu r hr
  let C : VariableChange R := ⟨u, r, s, t⟩
  have e : C.map ι = c := by ext <;> assumption
  refine ⟨C, e, map_injective (IsFractionRing.injective R K) ?_⟩
  change (C • V).map ι = W.map ι
  rw [← map_variableChange, e, h]

end

end EffectiveBSD.GoodEuler
