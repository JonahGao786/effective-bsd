/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import Mathlib.Computability.Primrec.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Nonvanishing from signed dyadic enclosures

Each endpoint numerator is a difference of two naturals. The precision
request and the common denominator exponent need not coincide.
-/

namespace EffectiveBSD.Kummer

abbrev Window := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

noncomputable def lower (w : Window) : ℝ :=
  ((w.1.1 : ℝ) - w.1.2) / 2 ^ w.2.2

noncomputable def upper (w : Window) : ℝ :=
  ((w.2.1.1 : ℝ) - w.2.1.2) / 2 ^ w.2.2

def excludes (w : Window) : Bool :=
  decide (w.1.2 < w.1.1) || decide (w.2.1.1 < w.2.1.2)

theorem primrec_excludes : Primrec excludes :=
  Primrec.or.comp
    (Primrec.nat_lt.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .fst)).decide
    (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.fst.comp .snd))
      (Primrec.snd.comp (Primrec.fst.comp .snd))).decide

theorem excludes_iff (w : Window) :
    excludes w = true ↔ 0 < lower w ∨ upper w < 0 := by
  have h : 0 < (2 : ℝ) ^ w.2.2 := pow_pos (by norm_num) _
  simp only [excludes, Bool.or_eq_true, decide_eq_true_eq, lower, upper,
    lt_div_iff₀ h, div_lt_iff₀ h, zero_mul, sub_pos, sub_neg, Nat.cast_lt]

def Encloses (z : ℂ) (v : ℕ → Window) : Prop :=
  z.im = 0 ∧ ∀ i, lower (v i) ≤ z.re ∧ z.re ≤ upper (v i) ∧
    upper (v i) - lower (v i) ≤ 1 / 2 ^ i

theorem excludes_eventually_iff {z : ℂ} {v : ℕ → Window} (hv : Encloses z v) :
    (∃ i, excludes (v i) = true) ↔ z ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ rfl
    obtain ⟨hl, hu, _⟩ := hv.2 i
    rcases (excludes_iff _).mp hi with h | h
    · exact (not_le.mpr h) hl
    · exact (not_le.mpr h) hu
  · intro hz
    have h : 0 < |z.re| := abs_pos.mpr fun h => hz (Complex.ext h hv.1)
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1 / |z.re|) (by norm_num : (1 : ℝ) < 2)
    have hprec : 1 / (2 : ℝ) ^ i < |z.re| := by
      rw [div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _), mul_comm]
      exact (div_lt_iff₀ h).mp hi
    obtain ⟨hl, hu, hw⟩ := hv.2 i
    refine ⟨i, (excludes_iff _).mpr ?_⟩
    by_contra h'
    obtain ⟨hl', hu'⟩ := not_or.mp h'
    have small : |z.re| ≤ upper (v i) - lower (v i) := by
      exact abs_le.mpr ⟨by linarith [le_of_not_gt hu'], by linarith [le_of_not_gt hl']⟩
    exact (not_le.mpr hprec) (small.trans hw)

end EffectiveBSD.Kummer
