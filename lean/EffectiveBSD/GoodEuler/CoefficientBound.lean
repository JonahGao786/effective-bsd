/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.GoodSeries
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# An elementary summable majorant

The two-ordinates bound gives |aₚ| ≤ p without the Hasse bound.
The local recurrence then yields |aₙ| ≤ n², enough for absolute
convergence of the incomplete Dirichlet series on Re(s) > 3.
-/

namespace EffectiveBSD.GoodEuler

open ZCode RationalPoints OAI.NumberTheory.RankCircuits.HW

theorem traceCode_bound {c : ZModel} {p : ℕ} [Fact p.Prime]
    (h : excluded c p = false) : |val (traceCode c p)| ≤ (p : ℤ) := by
  have hb := VC.point_card_bound (reducedCurve c p)
  rw [Nat.card_zmod] at hb
  rw [traceCode_eq h, abs_le]
  omega

theorem sequence_bound (z : ZCode × ℕ) (hp : 2 ≤ z.2) (ht : |val z.1| ≤ (z.2 : ℤ)) (k : ℕ) :
    |val (sequence z k).1| ≤ ((z.2 : ℤ)^k)^2 ∧
    |val (sequence z k).2| ≤ ((z.2 : ℤ)^k)^2 := by
  have hp' : (2 : ℤ) ≤ z.2 := by exact_mod_cast hp
  have hp0 : (0 : ℤ) ≤ z.2 := by omega
  induction k with
  | zero => simp [sequence]
  | succ k ih =>
    rw [pow_succ (z.2 : ℤ) k, mul_pow]
    constructor
    · rw [sequence_succ]
      calc
        _ ≤ |val z.1 * val (sequence z k).1| + |(z.2 : ℤ) * val (sequence z k).2| :=
          by rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (le_of_eq (by rw [abs_neg]))
        _ ≤ (z.2 : ℤ) * ((z.2 : ℤ)^k)^2 + (z.2 : ℤ) * ((z.2 : ℤ)^k)^2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp0]
          exact add_le_add (mul_le_mul ht ih.1 (abs_nonneg _) hp0)
            (mul_le_mul_of_nonneg_left ih.2 hp0)
        _ = ((z.2 : ℤ)^k)^2 * (2 * (z.2 : ℤ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    · change |val (sequence z k).1| ≤ _
      exact ih.1.trans (le_mul_of_one_le_right (sq_nonneg _) (by nlinarith))

theorem powerCode_bound (c : ZModel) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |val (powerCode (c,p) k)| ≤ ((p : ℤ)^k)^2 := by
  cases h : excluded c p with
  | true =>
    by_cases hk : k = 0
    · simp [hk]
    · simp only [powerCode, h, Bool.cond_true, ite_eq_right hk, val_lit, Nat.cast_zero,
        abs_zero]
      exact sq_nonneg _
  | false =>
    have _ : Fact p.Prime := ⟨hp⟩
    simp only [powerCode, h, Bool.cond_false]
    exact (sequence_bound (traceCode c p,p) hp.two_le (traceCode_bound h) k).1

theorem goodCoeff_bound (m : Model) (n : ℕ) :
    |val (goodCoeff m n)| ≤ (n : ℤ)^2 := by
  by_cases hn : n = 0
  · simp [hn, goodCoeff, coeffCode]
  rw [goodCoeff_eq m hn, Finset.abs_prod]
  have hf : (∏ p ∈ n.primeFactors, (p : ℤ)^n.factorization p) = (n : ℤ) := by
    have h := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact_mod_cast h
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((p : ℤ)^n.factorization p)^2 :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun p hp => powerCode_bound _ (Nat.mem_primeFactors.mp hp).1 _)
    _ = _ := by rw [Finset.prod_pow, hf]

theorem incompleteCoeff_bound (m : Model) (n : ℕ) :
    |incompleteCoeff m n| ≤ (n : ℤ)^2 := by
  rw [← goodCoeff_spec]
  exact goodCoeff_bound m n

noncomputable def complexCoeff (m : Model) (n : ℕ) : ℂ := (incompleteCoeff m n : ℂ)

theorem complexCoeff_bound (m : Model) (n : ℕ) :
    ‖complexCoeff m n‖ ≤ (n : ℝ)^2 := by
  rw [complexCoeff, Complex.norm_intCast]
  exact_mod_cast incompleteCoeff_bound m n

theorem incomplete_summable (m : Model) {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable (complexCoeff m) s := by
  apply LSeriesSummable_of_le_const_mul_rpow hs
  refine ⟨1, fun n _ => ?_⟩
  simpa only [one_mul, show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two] using
    complexCoeff_bound m n

end EffectiveBSD.GoodEuler
