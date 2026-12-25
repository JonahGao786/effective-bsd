/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.TransferBound

/-! A computable bound for the Fourier sum given a bound for the level. -/

namespace EffectiveBSD.GoodEuler

open RationalPoints OAI.NumberTheory.RankCircuits

def growthCost (m : Model) (u : ℕ) : ℕ := 144 * u^3 * correctionCost m

theorem prim_growthCost : Primrec₂ growthCost :=
  Primrec₂.mk (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const 144) (prim_nat_pow.comp .snd (.const 3)))
    (prim_correctionCost.comp .fst))

theorem computable_growthCost {U : Model → ℕ} (hu : Computable U) :
    Computable (fun m => growthCost m (U m)) :=
  prim_growthCost.to_comp.comp Computable.id hu

/-- Effective estimate in the form required by the Mellin/log-moment step.
The upper bound u is the only level information used by the bound. -/
theorem incomplete_small (m : Model) [(curve m).IsElliptic] {L : ℂ → ℂ}
    (hL : HW.IsLFunction (curve m) L) {a : ℕ → ℂ} {r : ℝ} {N u : ℕ} (hu : N ≤ u)
    (h₀ : a 0 = 0) (hd : ∀ s : ℂ, r < s.re → LSeriesHasSum a s (L s))
    (hs : ∀ t : ℝ, 0 < t → Summable (expTerm a t))
    (hb : ∀ t : ℝ, 0 < t → ‖∑' n, expTerm a t n‖ ≤ 144 * (N : ℝ)^3 * t^2)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ‖∑' n, expTerm (complexCoeff m) t n‖ ≤ (growthCost m u : ℝ) * t := by
  refine (incomplete_exp_bound m hL (by positivity) h₀ hd hs hb ht).trans ?_
  rw [growthCost]
  push_cast
  have ht2 : t^2 ≤ t := by nlinarith
  gcongr

end EffectiveBSD.GoodEuler
