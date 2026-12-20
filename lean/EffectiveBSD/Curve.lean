/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Torsion
import EffectiveBSD.Triangles

namespace EffectiveBSD

/-- The equation used for the rank test, in the type of the upstream statement. -/
abbrev congruentCurve (n : ℕ) : WeierstrassCurve ℚ :=
  CongruentTorsion.E (n : ℚ)

theorem congruentCurve_discriminant (n : ℕ) :
    (congruentCurve n).Δ = 64 * (n : ℚ)^6 := by
  simp only [WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem congruentCurve_isElliptic {n : ℕ} (hn : 0 < n) :
    (congruentCurve n).IsElliptic := by
  constructor
  rw [congruentCurve_discriminant, isUnit_iff_ne_zero]
  positivity

/-- For positive area the signed convention and strictly positive sides agree. -/
theorem congruent_iff_signed {n : ℕ} (hn : 0 < n) :
    CongruentNumber n ↔ CongruentTorsion.congruentNumber n := by
  constructor
  · rintro ⟨a, b, c, _, _, _, h, e⟩
    exact ⟨a, b, c, h, by linear_combination -e / 2⟩
  · rintro ⟨a, b, c, h, e⟩
    have hab : a * b = 2 * (n : ℚ) := by rw [e]; ring
    have hpos : 0 < a * b := by rw [hab]; positivity
    have ha : a ≠ 0 := left_ne_zero_of_mul hpos.ne'
    have hb : b ≠ 0 := right_ne_zero_of_mul hpos.ne'
    have hc : c ≠ 0 := by
      intro hc
      have h' := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
      rw [h, hc, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h'
      exact (lt_irrefl _ h')
    refine ⟨|a|, |b|, |c|, abs_pos.mpr ha, abs_pos.mpr hb, abs_pos.mpr hc, ?_, ?_⟩
    · simpa only [sq_abs] using h
    · rw [← abs_mul, abs_of_pos hpos, hab]

theorem congruent_iff_infinite_order {n : ℕ} (hn : 0 < n) :
    CongruentNumber n ↔ ∃ P : (congruentCurve n).toAffine.Point, ¬ IsOfFinAddOrder P :=
  (congruent_iff_signed hn).trans (CongruentTorsion.congruentNumber_iff hn.ne')

theorem congruent_iff_rank {n : ℕ} (hn : 0 < n) :
    CongruentNumber n ↔ Module.rank ℤ (congruentCurve n).toAffine.Point ≠ 0 :=
  (congruent_iff_signed hn).trans (CongruentTorsion.congruentNumber_iff_rank hn.ne')

/-- An actual rank algorithm on this family suffices. No condition on the
output for the singular curve at zero is imposed. -/
theorem computable_congruent_of_rank {r : ℕ → ℕ}
    (hr : Computable r)
    (spec : ∀ n, 0 < n → Module.rank ℤ (congruentCurve n).toAffine.Point = (r n : Cardinal)) :
    ComputablePred CongruentNumber := by
  apply ComputablePred.computable_iff.mpr
  have hlt : Primrec (fun m : ℕ => decide (0 < m)) :=
    (Primrec.nat_lt.comp (.const 0) .id).decide
  refine ⟨(fun n => decide (0 < n * r n)), hlt.to_comp.comp
    (Primrec.nat_mul.to_comp.comp .id hr), funext (fun n => propext ?_)⟩
  by_cases hn : n = 0
  · subst n
    simp [not_congruent_zero]
  have hp := Nat.pos_of_ne_zero hn
  rw [congruent_iff_rank hp, spec n hp, decide_eq_true_eq]
  simp [Nat.mul_pos_iff_of_pos_left hp, Nat.pos_iff_ne_zero]

end EffectiveBSD
