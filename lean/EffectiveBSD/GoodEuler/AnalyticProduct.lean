/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.CoefficientBound
import EffectiveBSD.GoodEuler.FormalProduct
import EffectiveBSD.GoodEuler.LocalSum

/-!
# The analytic incomplete Euler product

Absolute convergence suffices to identify the Dirichlet series with the
product of actual Hasse--Weil factors outside the chosen discriminant.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open RationalPoints

@[simp] theorem complexCoeff_zero (m : Model) : complexCoeff m 0 = 0 := by
  simp [complexCoeff, incompleteCoeff]

@[simp] theorem complexCoeff_one (m : Model) : complexCoeff m 1 = 1 := by
  simp only [complexCoeff, incompleteCoeff_eq, (incompleteEuler_multiplicative m).1, Int.cast_one]

theorem complexCoeff_mul (m : Model) {a b : ℕ} (hab : a.Coprime b) :
    complexCoeff m (a*b) = complexCoeff m a * complexCoeff m b := by
  simp only [complexCoeff, incompleteCoeff_eq,
    (incompleteEuler_multiplicative m).2 hab, Int.cast_mul]

theorem dirichletTerm_mul (m : Model) (s : ℂ) {a b : ℕ} (hab : a.Coprime b) :
    LSeries.term (complexCoeff m) s (a*b) =
      LSeries.term (complexCoeff m) s a * LSeries.term (complexCoeff m) s b := by
  simp only [LSeries.term_def₀ (complexCoeff_zero m), complexCoeff_mul m hab, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]
  ring

theorem dirichletTerm_pow (m : Model) (s : ℂ) (p : Nat.Primes) (k : ℕ) :
    LSeries.term (complexCoeff m) s (p.val^k) = weightedTerm m p.val s k := by
  rw [LSeries.term_def₀ (complexCoeff_zero m), complexCoeff, incompleteCoeff_eq, incompleteEuler_pow,
    Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, weightedTerm]

theorem incomplete_hasProd_of_summable (m : Model) (s : ℂ)
    (hs : LSeriesSummable (complexCoeff m) s) :
    HasProd (incompleteFactor m s) (LSeries (complexCoeff m) s) := by
  let f := LSeries.term (complexCoeff m) s
  have hsum : Summable f := hs
  have hzero : f 0 = 0 := LSeries.term_zero _ _
  have hone : f 1 = 1 := by simp [f]
  have hmul : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a * f b := fun h => dirichletTerm_mul m s h
  have hprod := EulerProduct.eulerProduct_hasProd hone hmul hsum.norm hzero
  have he : incompleteFactor m s = fun p : Nat.Primes => ∑' k, f (p.val^k) := by
    funext p
    have hfun : (fun k => f (p.val^k)) = weightedTerm m p.val s :=
      funext (dirichletTerm_pow m s p)
    have localSum : Summable (fun k => f (p.val^k)) :=
      hsum.comp_injective (Nat.pow_right_injective p.property.one_lt)
    rw [hfun] at localSum ⊢
    exact (weightedTerm_tsum m p s localSum).symm
  rw [he]
  exact hprod

theorem incomplete_hasProd (m : Model) {s : ℂ} (hs : 3 < s.re) :
    HasProd (incompleteFactor m s) (LSeries (complexCoeff m) s) :=
  incomplete_hasProd_of_summable m s (incomplete_summable m hs)

end EffectiveBSD.GoodEuler
