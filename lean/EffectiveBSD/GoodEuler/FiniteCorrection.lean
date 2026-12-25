/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.AnalyticProduct
import EffectiveBSD.GoodEuler.LocalPolynomial
import EffectiveBSD.GoodEuler.ExcludedPrimes
import Mathlib.Analysis.Analytic.Order

/-!
# Removing the raw-discriminant Euler factors

For any Hasse--Weil L-function in the sense used by the upstream rank
statement, multiplying by the finitely many omitted denominators produces
an entire continuation of the computable series and preserves its order
at the center.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open RationalPoints OAI.NumberTheory.RankCircuits

def correction (m : Model) (s : ℂ) : ℂ :=
  ∏ p ∈ omittedPrimes m, localDenom (curve m) p s

def correctionTerm (m : Model) (s : ℂ) (p : Nat.Primes) : ℂ :=
  if p ∈ omittedPrimes m then localDenom (curve m) p s else 1

theorem correction_analytic (m : Model) (s : ℂ) : AnalyticAt ℂ (correction m) s :=
  (omittedPrimes m).analyticAt_fun_prod (f := localDenom (curve m))
    (fun p _ => localDenom_analytic _ p s)

theorem correction_ne_zero (m : Model) {s : ℂ} (hs : 1 ≤ s.re) : correction m s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ => localDenom_ne_zero _ p hs

theorem correction_hasProd (m : Model) (s : ℂ) : HasProd (correctionTerm m s) (correction m s) := by
  have he : correction m s = ∏ p ∈ omittedPrimes m, correctionTerm m s p :=
    Finset.prod_congr rfl fun p hp => by simp [correctionTerm, hp]
  rw [he]
  exact hasProd_prod_of_ne_finset_one fun p hp => by simp [correctionTerm, hp]

theorem correctionTerm_mul (m : Model) [(curve m).IsElliptic]
    {s : ℂ} (hs : 1 ≤ s.re) (p : Nat.Primes) :
    HW.localFactor (curve m) s p * correctionTerm m s p = incompleteFactor m s p := by
  by_cases hp : p ∈ omittedPrimes m
  · have he := (mem_omittedPrimes m p).mp hp
    simp only [correctionTerm, hp, ite_true, incompleteFactor, he, localFactor_eq]
    exact inv_mul_cancel₀ (localDenom_ne_zero (curve m) p hs)
  · have he := mt (mem_omittedPrimes m p).mpr hp
    simp [incompleteFactor, correctionTerm, he, hp]

def corrected (m : Model) (L : ℂ → ℂ) : ℂ → ℂ := L * correction m

theorem corrected_analytic (m : Model) (L : ℂ → ℂ) (hL : HW.IsLFunction (curve m) L)
    (s : ℂ) : AnalyticAt ℂ (corrected m L) s :=
  (hL.1.analyticAt s).mul (correction_analytic m s)

theorem corrected_order (m : Model) (L : ℂ → ℂ) (hL : HW.IsLFunction (curve m) L)
    {s : ℂ} (hs : 1 ≤ s.re) :
    analyticOrderAt (corrected m L) s = analyticOrderAt L s := by
  have hc := correction_analytic m s
  rw [corrected, analyticOrderAt_mul (hL.1.analyticAt _) hc,
    hc.analyticOrderAt_eq_zero.mpr (correction_ne_zero m hs), add_zero]

theorem corrected_central_order (m : Model) (L : ℂ → ℂ) (hL : HW.IsLFunction (curve m) L) :
    analyticOrderAt (corrected m L) 1 = analyticOrderAt L 1 :=
  corrected_order m L hL (by simp)

theorem corrected_hasProd (m : Model) [(curve m).IsElliptic]
    (L : ℂ → ℂ) (hL : HW.IsLFunction (curve m) L) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasProd (incompleteFactor m s) (corrected m L s) := by
  have full := hL.2 s hs
  have h := full.mul (correction_hasProd m s)
  have he : (fun p => HW.localFactor (curve m) s p * correctionTerm m s p) =
      incompleteFactor m s := funext (correctionTerm_mul m (by linarith))
  rw [he] at h
  exact h

theorem corrected_eq_series (m : Model) [(curve m).IsElliptic]
    (L : ℂ → ℂ) (hL : HW.IsLFunction (curve m) L) {s : ℂ} (hs : 3 < s.re) :
    corrected m L s = LSeries (complexCoeff m) s :=
  (corrected_hasProd m L hL (by linarith : 3 / 2 < s.re)).unique (incomplete_hasProd m hs)

/-- An entire continuation of the actually computed sequence, with exactly
the original analytic order at one. -/
theorem goodCoeff_continuation (m : Model) [(curve m).IsElliptic]
    (L : ℂ → ℂ) (hL : HW.IsLFunction (curve m) L) :
    ∃ I : ℂ → ℂ, Differentiable ℂ I ∧ analyticOrderAt I 1 = analyticOrderAt L 1 ∧
      ∀ s : ℂ, 3 < s.re → I s = LSeries (fun n => (ZCode.val (goodCoeff m n) : ℂ)) s := by
  refine ⟨corrected m L, fun z => (corrected_analytic m L hL z).differentiableAt,
    corrected_central_order m L hL, ?_⟩
  intro s hs
  simp only [goodCoeff_spec]
  exact corrected_eq_series m L hL hs

end EffectiveBSD.GoodEuler
