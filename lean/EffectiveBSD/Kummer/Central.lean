/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Kummer.QuotientClasses
public import OAI.NumberTheory.BSD.Statement
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Analytic certificates for the Mathlib affine model

All results here take the pinned rank statement as an explicit argument.
No comparison with the SAV point group is assumed or used.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

open OAI.NumberTheory

variable (bsd : BSD.MainStatement) (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
  (L : ℂ → ℂ) (hL : EllipticRank.IsLFunction E L)

include bsd hE hL

/-- The natural-number rank agrees with a finite analytic order. -/
theorem order_eq_affine_rank :
    analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) := by
  obtain ⟨a, ha, hr⟩ := (bsd E hE).2 L hL
  have h : Module.finrank ℤ E.toAffine.Point = a := Module.finrank_eq_of_rank_eq hr
  rw [h, ha]

/-- Positive affine rank is equivalent to vanishing at the central point. -/
theorem positive_affine_rank_iff :
    0 < Module.finrank ℤ E.toAffine.Point ↔ L 1 = 0 := by
  rw [← (hL.1.analyticAt 1).analyticOrderAt_ne_zero, order_eq_affine_rank bsd E hE L hL]
  simp [Nat.pos_iff_ne_zero]

/-- This implication leaves the sign identity and the nonzero completion
factor explicit. It does not establish the sign for a twist family. -/
theorem positive_affine_rank_of_sign (factor : ℂ) (hf : factor ≠ 0)
    (hs : factor * L 1 = -(factor * L 1)) : 0 < Module.finrank ℤ E.toAffine.Point := by
  apply (positive_affine_rank_iff bsd E hE L hL).mpr
  exact (mul_eq_zero.mp (CharZero.eq_neg_self_iff.mp hs)).resolve_left hf

theorem rank_isLeast_derivative :
    IsLeast {a : ℕ | iteratedDeriv a L 1 ≠ 0} (Module.finrank ℤ E.toAffine.Point) := by
  have h := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hL.1.analyticAt 1)).mp
    (order_eq_affine_rank bsd E hE L hL)
  exact ⟨h.2, fun a ha => Nat.le_of_not_lt (fun hlt => ha (h.1 a hlt))⟩

variable [Module.Finite ℤ E.toAffine.Point]

/-- A nonzero derivative and enough pairwise distinct classes modulo two
suffice. The derivatives of smaller order need no zero certificates. -/
theorem affine_rank_iff_certificate (a : ℕ) :
    Module.finrank ℤ E.toAffine.Point = a ↔
      iteratedDeriv a L 1 ≠ 0 ∧
      ∃ u : Fin (2 ^ a * Nat.card (killed E.toAffine.Point 2)) → E.toAffine.Point,
        Separate 2 u := by
  have h := rank_isLeast_derivative bsd E hE L hL
  rw [← rank_ge_iff_separate E.toAffine.Point Nat.one_lt_two]
  constructor
  · rintro rfl
    exact ⟨h.1, le_rfl⟩
  · rintro ⟨hd, hl⟩
    exact le_antisymm (h.2 hd) hl

/-- An explicit stage formulation. The derivative test may accept an order
only after arbitrarily many approximation steps. -/
theorem affine_rank_iff_stage (points : ℕ → E.toAffine.Point)
    (hpoints : Function.Surjective points) (test : ℕ → ℕ → Prop)
    (htest : ∀ a : ℕ, (∃ i : ℕ, test a i) ↔ iteratedDeriv a L 1 ≠ 0) (a : ℕ) :
    Module.finrank ℤ E.toAffine.Point = a ↔
      ∃ i j : ℕ, test a i ∧
        Nat.card (killed E.toAffine.Point 2) * 2 ^ a ≤
          initialClasses E.toAffine.Point points 2 j := by
  have h := rank_isLeast_derivative bsd E hE L hL
  constructor
  · rintro rfl
    obtain ⟨i, hi⟩ := (htest _).mpr h.1
    obtain ⟨j, hj⟩ := initialClasses_exhaust E.toAffine.Point points hpoints Nat.two_pos
    exact ⟨i, j, hi, (hj j le_rfl).ge⟩
  · rintro ⟨i, j, hi, hj⟩
    have hle := hj.trans (initialClasses_le E.toAffine.Point points Nat.two_pos j)
    exact le_antisymm (h.2 ((htest _).mp ⟨i, hi⟩)) ((Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
      (Nat.le_of_mul_le_mul_left hle (card_killed_fg_pos E.toAffine.Point Nat.two_pos)))

end EffectiveBSD.Kummer
