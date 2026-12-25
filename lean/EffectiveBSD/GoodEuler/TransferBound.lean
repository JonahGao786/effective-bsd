/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.FiniteCorrection
import EffectiveBSD.GoodEuler.CorrectionCost
import EffectiveBSD.GoodEuler.LocalShape
import EffectiveBSD.GoodEuler.BoundedExpansion
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Transferring a uniform Fourier bound through omitted Euler factors

An expansion for the full L-function on any right half-plane, with a
computably bounded Fourier sum, gives a bound for our actual sequence.
Dirichlet-series uniqueness removes the need for Hecke recurrences.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open RationalPoints OAI.NumberTheory.RankCircuits Filter

variable {r H : ℝ} {L : ℂ → ℂ}

theorem BoundedExpansion.localDenom (h : BoundedExpansion r H L) (hH : 0 ≤ H)
    (E : WeierstrassCurve ℚ) (p : Nat.Primes) :
    BoundedExpansion r (H * localCost p.val)
      (fun s => L s * GoodEuler.localDenom E p s) := by
  obtain ⟨a,b,ha,hb,he⟩ := localDenom_shape E p
  simp only [he, localCost, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  exact h.quadratic hH p.property.pos a b ha hb

theorem BoundedExpansion.finite_product (h : BoundedExpansion r H L) (hH : 0 ≤ H)
    (E : WeierstrassCurve ℚ) (S : Finset Nat.Primes) :
    BoundedExpansion r (H * ∏ p ∈ S, (localCost p.val : ℝ))
      (fun s => L s * ∏ p ∈ S, GoodEuler.localDenom E p s) := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert p S hp ih =>
    have hpos : 0 ≤ H * ∏ q ∈ S, (localCost q.val : ℝ) :=
      mul_nonneg hH (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    simpa only [Finset.prod_insert hp, mul_left_comm, mul_comm, mul_assoc]
      using ih.localDenom hpos E p

theorem BoundedExpansion.correction (h : BoundedExpansion r H L) (hH : 0 ≤ H)
    (m : Model) : BoundedExpansion r (H * correctionCost m) (corrected m L) := by
  rw [correctionCost_eq, Nat.cast_prod]
  exact h.finite_product hH (curve m) (omittedPrimes m)

theorem BoundedExpansion.bound {a : ℕ → ℂ} (h : BoundedExpansion r H L)
    (h₀ : a 0 = 0) {q : ℝ}
    (hL : ∀ s : ℂ, q < s.re → LSeriesHasSum a s (L s)) {t : ℝ} (ht : 0 < t) :
    ‖∑' n, expTerm a t n‖ ≤ H*t^2 := by
  obtain ⟨b, hb₀, hb, he⟩ := h
  have ha' : LSeries.abscissaOfAbsConv a < ⊤ :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (x := q) (fun y hy => (hL y hy).LSeriesSummable)).trans_lt (EReal.coe_lt_top _)
  have hb' : LSeries.abscissaOfAbsConv b < ⊤ :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (x := r) (fun y hy => (hb y hy).LSeriesSummable)).trans_lt (EReal.coe_lt_top _)
  have heq : a = b := by
    funext n
    by_cases hn : n = 0
    · rw [hn, h₀, hb₀]
    refine LSeries.eq_of_LSeries_eventually_eq ha' hb' ?_ hn
    filter_upwards [eventually_gt_atTop q, eventually_gt_atTop r] with x hx hx'
    exact (hL x hx).LSeries_eq.trans (hb x hx').LSeries_eq.symm
  obtain ⟨z, hs, hz⟩ := he t ht
  rw [heq, hs.tsum_eq]
  exact hz

/-- Transfer from any Fourier expansion satisfying the full Dirichlet series
on a right half-plane. The resulting constant depends only on the supplied
bound and the explicit list of omitted primes. -/
theorem incomplete_exp_bound (m : Model) [(curve m).IsElliptic]
    (hL : HW.IsLFunction (curve m) L) {a : ℕ → ℂ} (hH : 0 ≤ H) (h₀ : a 0 = 0)
    (hd : ∀ s : ℂ, r < s.re → LSeriesHasSum a s (L s))
    (hs : ∀ t : ℝ, 0 < t → Summable (expTerm a t))
    (hb : ∀ t : ℝ, 0 < t → ‖∑' n, expTerm a t n‖ ≤ H*t^2)
    {t : ℝ} (ht : 0 < t) :
    ‖∑' n, expTerm (complexCoeff m) t n‖ ≤ H * correctionCost m * t^2 := by
  have h : BoundedExpansion r H L :=
    ⟨a, h₀, hd, fun t ht => ⟨_, (hs t ht).hasSum, hb t ht⟩⟩
  refine (h.correction hH m).bound (q := 3) (complexCoeff_zero m) ?_ ht
  intro s hs'
  exact LSeriesHasSum_iff.mpr ⟨incomplete_summable m hs',
    (corrected_eq_series m L hL hs').symm⟩

end EffectiveBSD.GoodEuler
