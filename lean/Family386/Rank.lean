/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Curve
import OAI.NumberTheory.BSD.Statement
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Rank and the central value with the pinned definitions

`BSD.MainStatement` is an argument in this file. No comparator challenge
or local assertion of the theorem is imported.
-/

namespace EffectiveBSD
open OAI.NumberTheory

theorem congruent_iff_central (bsd : BSD.MainStatement)
    {n : ℕ} (hn : 0 < n) {L : ℂ → ℂ} (hL : EllipticRank.IsLFunction (congruentCurve n) L) :
    CongruentNumber n ↔ L 1 = 0 := by
  obtain ⟨a, ha, hr⟩ := (bsd _ (congruentCurve_isElliptic hn)).2 L hL
  rw [congruent_iff_rank hn, ← (hL.1.analyticAt 1).analyticOrderAt_ne_zero, ha]
  change EllipticRank.pointRank (congruentCurve n) ≠ 0 ↔ _
  rw [hr]
  simp

theorem congruent_of_negative_sign (bsd : BSD.MainStatement)
    {n : ℕ} (hn : 0 < n) {L : ℂ → ℂ} (hL : EllipticRank.IsLFunction (congruentCurve n) L)
    {factor : ℂ} (hf : factor ≠ 0) (hs : factor * L 1 = -(factor * L 1)) :
    CongruentNumber n := by
  apply (congruent_iff_central bsd hn hL).mpr
  exact (mul_eq_zero.mp (CharZero.eq_neg_self_iff.mp hs)).resolve_left hf

/-- Only the implication from the sign to vanishing is needed here. -/
theorem congruent_of_residue_from_vanishing (bsd : BSD.MainStatement)
    (vanish : ∀ d : ℕ, 0 < d → Squarefree d →
      (d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7) →
      ∀ L, EllipticRank.IsLFunction (congruentCurve d) L → L 1 = 0)
    {n : ℕ} (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : CongruentNumber n := by
  have hn : 0 < n := by omega
  have hd := squarefreePart_pos hn
  obtain ⟨L, hL, _⟩ := (bsd _ (congruentCurve_isElliptic hd)).1
  apply (congruent_iff_squarefreePart n).mpr
  apply (congruent_iff_central bsd hd hL).mpr
  apply vanish _ hd (squarefree_squarefreePart hn) _ L hL
  rwa [squarefreePart_mod8_eq (show ¬4 ∣ n by omega)]

/-- A statement of the remaining central-value input with the normalization
and multiplicity conventions of the finite sums. -/
def TunnellVanishing : Prop :=
  ∀ d : ℕ, 0 < d → Squarefree d → ∀ L,
    EllipticRank.IsLFunction (congruentCurve d) L →
    (L 1 = 0 ↔ tunnellCoefficient d = 0)

theorem squarefreeCriterion_of_vanishing (bsd : BSD.MainStatement) (ht : TunnellVanishing) :
    SquarefreeCriterion := by
  intro n hn hsf
  have h4 : ¬4 ∣ n := by
    intro h
    have hu := Nat.isUnit_iff.mp (hsf 2 h)
    omega
  obtain ⟨L, hL, _⟩ := (bsd _ (congruentCurve_isElliptic hn)).1
  rw [congruent_iff_central bsd hn hL, ht n hn hsf L hL,
      tunnellTest_eq_true_iff_coefficient_zero h4]

theorem computable_congruent_of_vanishing (bsd : BSD.MainStatement) (ht : TunnellVanishing) :
    ComputablePred CongruentNumber :=
  computable_congruent_of_criterion (squarefreeCriterion_of_vanishing bsd ht)

end EffectiveBSD
