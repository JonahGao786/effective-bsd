/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Residues
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Computability.RE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EffectiveBSD

/-- Rational right triangles with all three sides strictly positive. -/
def CongruentNumber (n : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (n : ℚ)

theorem not_congruent_zero : ¬ CongruentNumber 0 := by
  rintro ⟨a, b, c, ha, hb, _, _, e⟩
  rw [Nat.cast_zero, mul_zero] at e
  exact (mul_pos ha hb).ne' e

theorem congruent_mul_sq_iff (n : ℕ) {s : ℕ} (hs : 0 < s) :
    CongruentNumber (n * s^2) ↔ CongruentNumber n := by
  have hs' : 0 < (s : ℚ) := by exact_mod_cast hs
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, ht, he⟩
    refine ⟨a / s, b / s, c / s, div_pos ha hs', div_pos hb hs', div_pos hc hs', ?_, ?_⟩
    · rw [div_pow, div_pow, div_pow, ← add_div, ht]
    · rw [div_mul_div_comm, he, Nat.cast_mul, Nat.cast_pow]
      field_simp
  · rintro ⟨a, b, c, ha, hb, hc, ht, he⟩
    refine ⟨a * s, b * s, c * s, mul_pos ha hs', mul_pos hb hs', mul_pos hc hs', ?_, ?_⟩
    · rw [mul_pow, mul_pow, mul_pow, ← add_mul, ht]
    · rw [mul_mul_mul_comm a _ b, he, Nat.cast_mul, Nat.cast_pow, sq, mul_assoc]

theorem congruent_iff_squarefreePart (n : ℕ) :
    CongruentNumber n ↔ CongruentNumber (squarefreePart n) := by
  have h := congruent_mul_sq_iff (squarefreePart n) (squareScale_pos n)
  rwa [squarefreePart_mul_sq] at h

/-- The geometric input still to be proved. This is a definition, with
no instance or axiom asserting it. Its scope is squarefree indices. -/
def SquarefreeCriterion : Prop :=
  ∀ n : ℕ, 0 < n → Squarefree n →
    (tunnellTest n = true ↔ CongruentNumber n)

theorem decision_iff (criterion : SquarefreeCriterion) (n : ℕ) :
    tunnellDecision n = true ↔ CongruentNumber n := by
  by_cases hn : n = 0
  · subst n
    simp [tunnellDecision, not_congruent_zero]
  have h := Nat.pos_of_ne_zero hn
  rw [tunnellDecision_of_pos h, congruent_iff_squarefreePart n]
  exact criterion _ (squarefreePart_pos h) (squarefree_squarefreePart h)

theorem computable_congruent_of_criterion (criterion : SquarefreeCriterion) :
    ComputablePred CongruentNumber := by
  apply ComputablePred.computable_iff.mpr
  exact ⟨tunnellDecision, computable_tunnellDecision,
    funext fun n => propext (decision_iff criterion n).symm⟩

theorem congruent_of_mod8_of_criterion (criterion : SquarefreeCriterion) {n : ℕ}
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : CongruentNumber n :=
  (decision_iff criterion n).mp (tunnellDecision_eq_true_of_mod8 h)

end EffectiveBSD
