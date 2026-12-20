/-
Evaluation of local factors via the exact quadratic recurrence. Convergence
is inherited from absolute convergence of the full series.
-/
import A1.Summable

open Complex
open ZInQ ZInQ.Literature ZInQ.Contrib.HeckeFE ZInQ.Contrib.HeckeAll

namespace EffectiveBSD.CM

theorem tsum_recurrence {f : ℕ → ℂ} {a b : ℂ}
    (hf : Summable f) (h0 : f 0 = 1) (h1 : f 1 = a)
    (hr : ∀ k : ℕ, f (k + 2) = a * f (k + 1) - b * f k) :
    ∑' k, f k = (1 - a + b)⁻¹ := by
  have ht : Summable (fun k : ℕ => f (k + 1)) := (summable_nat_add_iff 1).mpr hf
  have hs0 : (∑' k, f k) = 1 + ∑' k, f (k + 1) := by rw [← h0]; exact hf.tsum_eq_zero_add
  have hs1 : (∑' k, f (k + 1)) = a + ∑' k, f (k + 2) := by
    rw [← h1]; exact ht.tsum_eq_zero_add
  have hs2 : (∑' k, f (k + 2)) = a * (∑' k, f (k + 1)) - b * (∑' k, f k) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (ht.mul_left a).tsum_sub (hf.mul_left b)]
    exact tsum_congr hr
  apply eq_inv_of_mul_eq_one_left
  linear_combination (1 - a) * hs0 + hs1 + hs2

theorem eval_inverse_quadratic (a b z : ℂ) :
    let ψ := PowerSeries.invOfUnit (((1 - Polynomial.C a * Polynomial.X +
      Polynomial.C b * Polynomial.X ^ 2 : Polynomial ℂ)) : PowerSeries ℂ) 1
    Summable (fun k : ℕ => PowerSeries.coeff k ψ * z ^ k) →
      (∑' k, PowerSeries.coeff k ψ * z ^ k) = (1 - a * z + b * z ^ 2)⁻¹ := by
  intro ψ hsum
  obtain ⟨h0, h1, hr⟩ := coeff_inv_quadratic a b
  refine tsum_recurrence hsum ?_ ?_ ?_
  · simp only [ψ, h0, pow_zero, one_mul]
  · simp only [ψ, h1, pow_one]
  · intro k
    simp only [ψ, hr k, pow_add, pow_one]
    ring

theorem mapped_local_quadratic (d p : ℕ) :
    ∃ a b : ℂ, (cdEulerPoly d p).map (Int.castRingHom ℂ) =
      1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 := by
  unfold cdEulerPoly
  split_ifs
  · exact ⟨0, 0, by simp⟩
  · refine ⟨(Int.castRingHom ℂ) ((p : ℤ) + 1 -
        Nat.card (cdModel (ZMod p) d).toAffine.Point), (Int.castRingHom ℂ) p, ?_⟩
    simp

/-- The sum over all powers of a single prime evaluates the reciprocal polynomial. -/
theorem prime_power_eval {d : ℕ} (hsq : Squarefree d) {s : ℂ} (hs : 3 / 2 < s.re)
    (p : ℕ) [hp : Fact p.Prime] :
    (∑' k, LSeries.term (coeffs (shortCurve (-(d : ℚ) ^ 2))) s (p ^ k)) =
      ((cdEulerPoly d p).eval₂ (Int.castRingHom ℂ) ((p : ℂ) ^ (-s)))⁻¹ := by
  have hsum := summable_cd hsq hs
  unfold LSeriesSummable at hsum
  have hs' : Summable (fun k : ℕ =>
      LSeries.term (coeffs (shortCurve (-(d : ℚ) ^ 2))) s (p ^ k)) :=
    hsum.comp_injective (pow_right_strictMono₀ hp.out.one_lt).injective
  have hterm : ∀ k : ℕ, LSeries.term (coeffs (shortCurve (-(d : ℚ) ^ 2))) s (p ^ k) =
      ((eulerCoeff d p k : ℤ) : ℂ) * ((p : ℂ) ^ (-s)) ^ k := fun k => by
    rw [LSeries.term_of_ne_zero (pow_ne_zero k hp.out.ne_zero), coeffs,
      LFunction_cd_apply_prime_pow' hsq, div_eq_mul_inv, Nat.cast_pow,
      ← natCast_cpow_natCast_mul, cpow_nat_mul, cpow_neg, inv_pow]
    rfl
  obtain ⟨a, b, hab⟩ := mapped_local_quadratic d p
  rw [Polynomial.eval₂_eq_eval_map, hab]
  simp only [hterm, eulerCoeff_cast, hab] at hs' ⊢
  simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one] using
      eval_inverse_quadratic a b ((p : ℂ) ^ (-s)) hs'

end EffectiveBSD.CM
