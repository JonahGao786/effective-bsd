/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.GoodReduction
import OAI.NumberTheory.RankCircuits.Arithmetic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Analyticity and nonvanishing of the local denominators

The bound on the coefficient of a good local quadratic only uses the
elementary point count. The small primes obey the same argument.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open WeierstrassCurve OAI.NumberTheory.RankCircuits

private theorem primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
attribute [local instance] primeFact

def primePolynomial (E : WeierstrassCurve ℚ) (p : Nat.Primes) : Polynomial ℤ :=
  (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)

def localDenom (E : WeierstrassCurve ℚ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  (primePolynomial E p).eval₂ (Int.castRingHom ℂ) ((p.val : ℂ)^(-s))

theorem localFactor_eq (E : WeierstrassCurve ℚ) (s : ℂ) (p : Nat.Primes) :
    HW.localFactor E s p = (localDenom E p s)⁻¹ := rfl

theorem localDenom_analytic (E : WeierstrassCurve ℚ) (p : Nat.Primes) (s : ℂ) :
    AnalyticAt ℂ (localDenom E p) s := by
  have he : localDenom E p = fun z =>
      ((primePolynomial E p).map (Int.castRingHom ℂ)).eval
        (Complex.exp (Complex.log (p.val : ℂ) * (-z))) := by
    funext z
    rw [localDenom, Polynomial.eval₂_eq_eval_map,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero)]
  rw [he]
  exact Differentiable.analyticAt (by fun_prop) _

private theorem quadratic_nonzero {p : ℕ} {a : ℤ} {z : ℂ} (hp : 1 < p)
    (ha : |a| ≤ (p : ℤ)) (hz : ‖z‖ ≤ (p : ℝ)⁻¹) :
    1 - (a : ℂ)*z + (p : ℂ)*z^2 ≠ 0 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p := by linarith
  have ha' : |(a : ℝ)| ≤ p := by exact_mod_cast ha
  have hle : (p : ℝ) * ‖z‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hz hp₀.le).trans_eq (mul_inv_cancel₀ hp₀.ne')
  have hlt : ‖z‖ < 1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp')
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two] at hr hi
  by_cases him : z.im = 0
  · have hb : (a : ℝ)*z.re ≤ 1 := calc
      _ ≤ |(a : ℝ)*z.re| := le_abs_self _
      _ = |(a : ℝ)| * |z.re| := abs_mul _ _
      _ ≤ (p : ℝ) * ‖z‖ := mul_le_mul ha' (Complex.abs_re_le_norm z) (abs_nonneg _) hp₀.le
      _ ≤ 1 := hle
    rw [him] at hr
    by_cases hre : z.re = 0
    · simp [hre] at hr
    · nlinarith [mul_pos hp₀ (sq_pos_of_ne_zero hre)]
  have e : 2*(p : ℝ)*z.re = a := by
    have he : (2*(p : ℝ)*z.re - a) * z.im = 0 := by linear_combination hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right him)
  have hs : (p : ℝ) * ‖z‖^2 = 1 := by
    rw [← e] at hr
    rw [Complex.sq_norm]
    change (p : ℝ)*(z.re*z.re + z.im*z.im) = 1
    linear_combination -hr
  have hb : (p : ℝ)*‖z‖^2 < 1 := calc
    _ = ((p : ℝ)*‖z‖)*‖z‖ := by ring
    _ ≤ 1*‖z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ < 1 := by simpa using hlt
  exact hs.not_lt hb

open Polynomial in
theorem localDenom_ne_zero (E : WeierstrassCurve ℚ) (p : Nat.Primes)
    {s : ℂ} (hs : 1 ≤ s.re) : localDenom E p s ≠ 0 := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hz : ‖(p.val : ℂ)^(-s)‖ ≤ (p.val : ℝ)⁻¹ := by
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg hs)
  have hlt : ‖(p.val : ℂ)^(-s)‖ < 1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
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
    simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_one, eval₂_X,
      Int.coe_castRingHom, Int.cast_natCast]
    exact quadratic_nonzero p.property.one_lt ha hz
  · split
    · rw [eval₂_sub, eval₂_one, eval₂_X]
      intro h
      rw [← sub_eq_zero.mp h] at hlt
      simp at hlt
    · split
      · rw [eval₂_add, eval₂_one, eval₂_X]
        intro h
        rw [eq_neg_of_add_eq_zero_right h] at hlt
        simp at hlt
      · simp

end EffectiveBSD.GoodEuler
