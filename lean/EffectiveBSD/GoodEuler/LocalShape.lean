/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.LocalPolynomial

/-!
# Uniform local shape at arbitrary rational primes

For bounding the finite correction we only need two coefficients of
absolute value at most p. No choice of a bad polynomial is computed.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open WeierstrassCurve OAI.NumberTheory.RankCircuits

open Polynomial in
theorem localDenom_shape (E : WeierstrassCurve ℚ) (p : Nat.Primes) :
    ∃ a b : ℂ, ‖a‖ ≤ p.val ∧ ‖b‖ ≤ p.val ∧
      ∀ s : ℂ, localDenom E p s =
        1 - a * (p.val : ℂ)^(-s) + b * ((p.val : ℂ)^(-s))^2 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  have hq : Nat.card (IsLocalRing.ResidueField (PadicInt p.val)) = p.val :=
    (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)
  unfold localDenom primePolynomial WeierstrassCurve.localPolynomial
  rw [hq]
  split
  · let W := ((E.baseChange (Padic p.val)).minimal (PadicInt p.val)).reduction (PadicInt p.val)
    have _ : Finite (IsLocalRing.ResidueField (PadicInt p.val)) :=
      Nat.finite_of_card_ne_zero (by rw [hq]; exact p.property.ne_zero)
    have hb := HW.VC.point_card_bound W
    rw [hq] at hb
    have ha : |(p.val : ℤ)+1 - Nat.card W.toAffine.Point| ≤ p.val := by rw [abs_le]; omega
    refine ⟨((p.val : ℤ)+1 - Nat.card W.toAffine.Point : ℤ), p.val, ?_, ?_, fun s => ?_⟩
    · rw [Complex.norm_intCast]
      exact_mod_cast ha
    · simp
    · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_one, eval₂_X,
        Int.coe_castRingHom, Int.cast_natCast, W]
  · split
    · exact ⟨1, 0, by simpa using hp, by simp, fun s => by simp⟩
    · split
      · exact ⟨-1, 0, by simpa using hp, by simp, fun s => by simp⟩
      · exact ⟨0, 0, by simp, by simp, fun s => by simp⟩

end EffectiveBSD.GoodEuler
