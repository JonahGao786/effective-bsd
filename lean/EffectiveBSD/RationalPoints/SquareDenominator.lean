/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.RationalPoints.DirectGeometry

/-!
# Square denominators by elementary cancellation

For x = p/q and y = r/s in lowest terms the integral equation is
q² (q r² + s L) = s² C with gcd(C,q) = 1. First q divides s. Writing
s = q t, one gets q ∣ t² and t ∣ q, then t² ∣ q. No valuations are needed.
-/

namespace EffectiveBSD.RationalPoints.Torsion.Direct

open GoodEuler WeierstrassCurve

private theorem cancellation {q r s L C : ℤ} (hq : q ≠ 0)
    (hr : IsCoprime s r) (hc : IsCoprime q C)
    (he : q^2 * (q*r^2 + s*L) = s^2 * C) :
    ∃ t : ℕ, q.natAbs = t^2 := by
  have hs : q ∣ s := by
    apply (Int.pow_dvd_pow_iff (n := 2) (by decide)).mp
    exact hc.pow_left.dvd_of_dvd_mul_right ⟨_,he.symm⟩
  obtain ⟨t,rfl⟩ := hs
  rw [mul_pow] at he
  have h : q*r^2 + q*t*L = t^2*C := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hq)
    rw [he,mul_assoc]
  have ht : IsCoprime t r := hr.of_isCoprime_of_dvd_left (dvd_mul_left _ _)
  have hq' : q ∣ t^2 := by
    apply hc.dvd_of_dvd_mul_right
    rw [← h]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hsub : q*r^2 = t^2*C - q*t*L := eq_sub_of_add_eq h
  have htq : t ∣ q := by
    apply ht.pow_right.dvd_of_dvd_mul_right
    rw [hsub]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have htq' : t^2 ∣ q := by
    apply ht.pow.dvd_of_dvd_mul_right
    rw [hsub]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left
      (by rw [pow_two]; exact mul_dvd_mul htq (dvd_refl t)) _)
  refine ⟨t.natAbs, ?_⟩
  rw [← Int.natAbs_pow]
  exact Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hq') (Int.natAbs_dvd_natAbs.mpr htq')

theorem square_den {E : WeierstrassCurve ℤ} {x y : ℚ}
    (h : y^2 + (E.a₁ : ℚ)*x*y + (E.a₃ : ℚ)*y =
      x^3 + (E.a₂ : ℚ)*x^2 + (E.a₄ : ℚ)*x + E.a₆) :
    ∃ t : ℕ, x.den = t^2 := by
  let C := x.num^3 + (x.den : ℤ) *
    (E.a₂*x.num^2 + E.a₄*x.num*x.den + E.a₆*(x.den : ℤ)^2)
  let L := E.a₁*x.num*y.num + E.a₃*(x.den : ℤ)*y.num
  have hc : IsCoprime (x.den : ℤ) C := (rat_coprime x).symm.pow_right.add_mul_left_right _
  have he : (x.den : ℤ)^2 * ((x.den : ℤ)*y.num^2 + (y.den : ℤ)*L) =
      (y.den : ℤ)^2 * C := by
    apply Int.cast_injective (α := ℚ)
    unfold C L
    push_cast
    rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num]
    linear_combination (x.den : ℚ)^3 * (y.den : ℚ)^2 * h
  simpa using cancellation (by exact_mod_cast x.den_pos.ne') (rat_coprime y).symm hc he

private theorem scaled_equation {m : Model} {x y : ℚ}
    (he : (curve m).toAffine.Equation x y) :
    let u := X m x
    let v := (denominator m : ℚ)^3*y
    v^2 + ((W m).a₁ : ℚ)*u*v + ((W m).a₃ : ℚ)*v =
      u^3 + ((W m).a₂ : ℚ)*u^2 + ((W m).a₄ : ℚ)*u + (W m).a₆ := by
  rw [Affine.equation_iff] at he
  have h₁ : ((W m).a₁ : ℚ) = (denominator m : ℚ)^1 * (curve m).a₁ := by
    simpa [W, WeierstrassCurve.variableChange_a₁, scalingChange] using
      (congrArg WeierstrassCurve.a₁ (integralize_eq m)).symm
  have h₂ : ((W m).a₂ : ℚ) = (denominator m : ℚ)^2 * (curve m).a₂ := by
    simpa [W, WeierstrassCurve.variableChange_a₂, scalingChange] using
      (congrArg WeierstrassCurve.a₂ (integralize_eq m)).symm
  have h₃ : ((W m).a₃ : ℚ) = (denominator m : ℚ)^3 * (curve m).a₃ := by
    simpa [W, WeierstrassCurve.variableChange_a₃, scalingChange] using
      (congrArg WeierstrassCurve.a₃ (integralize_eq m)).symm
  have h₄ : ((W m).a₄ : ℚ) = (denominator m : ℚ)^4 * (curve m).a₄ := by
    simpa [W, WeierstrassCurve.variableChange_a₄, scalingChange] using
      (congrArg WeierstrassCurve.a₄ (integralize_eq m)).symm
  have h₆ : ((W m).a₆ : ℚ) = (denominator m : ℚ)^6 * (curve m).a₆ := by
    simpa [W, WeierstrassCurve.variableChange_a₆, scalingChange] using
      (congrArg WeierstrassCurve.a₆ (integralize_eq m)).symm
  dsimp only [X]
  rw [h₁,h₂,h₃,h₄,h₆]
  linear_combination (denominator m : ℚ)^6 * he

theorem square_X {m : Model} {x y : ℚ} (he : (curve m).toAffine.Equation x y) :
    ∃ t : ℕ, (X m x).den = t^2 :=
  square_den (E := W m) (y := (denominator m : ℚ)^3*y) (scaled_equation he)

end EffectiveBSD.RationalPoints.Torsion.Direct
