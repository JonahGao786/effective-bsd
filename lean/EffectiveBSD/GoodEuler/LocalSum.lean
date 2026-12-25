/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.GoodSeries
import OAI.NumberTheory.RankCircuits.Arithmetic
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Evaluating a convergent quadratic local recurrence

No choice of roots of the local quadratic is needed. Summing the recurrence
shows directly that the denominator times the sum equals one.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open ZCode RationalPoints

theorem recurrence_tsum (t : ℕ → ℂ) (A B : ℂ)
    (hs : Summable t) (h₀ : t 0 = 1) (h₁ : t 1 = A)
    (hr : ∀ n : ℕ, t (n+2) = A * t (n+1) - B * t n) :
    (∑' n, t n) = (1 - A + B)⁻¹ := by
  have hs' : Summable (fun n => t (n+1)) := (summable_nat_add_iff 1).mpr hs
  have e₀ := hs.tsum_eq_zero_add
  rw [h₀] at e₀
  have e₁ := hs'.tsum_eq_zero_add
  simp only [Nat.zero_add, h₁] at e₁
  have e₂ : (∑' n, t (n+2)) = A * (∑' n, t (n+1)) - B * (∑' n, t n) := by
    simp_rw [hr]
    rw [Summable.tsum_sub (hs'.mul_left A) (hs.mul_left B), tsum_mul_left, tsum_mul_left]
  have h : (1 - A + B) * (∑' n, t n) = 1 := by
    linear_combination (1-A) * e₀ + e₁ + e₂
  have hn : 1 - A + B ≠ 0 := left_ne_zero_of_mul_eq_one h
  calc
    _ = (1 - A + B)⁻¹ * ((1 - A + B) * (∑' n, t n)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    _ = _ := by rw [h, mul_one]

def sequenceTerm (a : ZCode) (p : ℕ) (z : ℂ) (k : ℕ) : ℂ :=
  (val (sequence (a,p) k).1 : ℂ) * z^k

theorem sequenceTerm_tsum (a : ZCode) (p : ℕ) (z : ℂ)
    (hs : Summable (sequenceTerm a p z)) :
    (∑' n, sequenceTerm a p z n) = (1 - val a * z + p * z^2)⁻¹ := by
  apply recurrence_tsum _ _ _ hs
  · simp [sequenceTerm, sequence]
  · simp [sequenceTerm, sequence, step]
  intro n
  have e : val (sequence (a,p) (n+2)).1 =
      val a * val (sequence (a,p) (n+1)).1 - p * val (sequence (a,p) n).1 := by
    rw [sequence_succ]
    rfl
  simp only [sequenceTerm, e, Int.cast_sub, Int.cast_mul, Int.cast_natCast, pow_succ]
  ring

def weightedTerm (m : Model) (p : ℕ) (s : ℂ) (k : ℕ) : ℂ :=
  (PowerSeries.coeff (R := ℤ) k (localSeries m p) : ℂ) * ((p : ℂ)^(-s))^k

def incompleteFactor (m : Model) (s : ℂ) (p : Nat.Primes) : ℂ :=
  if excluded (integralize m) p.val then 1
  else OAI.NumberTheory.RankCircuits.HW.localFactor (curve m) s p

theorem weightedTerm_tsum (m : Model) (p : Nat.Primes) (s : ℂ)
    (hs : Summable (weightedTerm m p.val s)) :
    (∑' n, weightedTerm m p.val s n) = incompleteFactor m s p := by
  have _ : Fact p.val.Prime := ⟨p.property⟩
  cases h : excluded (integralize m) p.val with
  | true =>
    have he (k : ℕ) : weightedTerm m p.val s k = if k = 0 then 1 else 0 := by
      by_cases hk : k = 0 <;> simp [weightedTerm, localSeries_omitted h, PowerSeries.coeff_one, hk]
    simp [incompleteFactor, h, he]
  | false =>
    have e : weightedTerm m p.val s =
        sequenceTerm (traceCode (integralize m) p.val) p.val ((p.val : ℂ)^(-s)) := by
      funext k
      rw [weightedTerm, localSeries_rec h, recurrenceSeries_coeff]
      rfl
    rw [e] at hs ⊢
    rw [sequenceTerm_tsum _ _ _ hs]
    simp only [incompleteFactor, h, Bool.false_eq_true, ite_false,
      OAI.NumberTheory.RankCircuits.HW.localFactor, localPolynomial_good h]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_one, Polynomial.eval₂_X,
      Int.coe_castRingHom, Int.cast_natCast]

end EffectiveBSD.GoodEuler
