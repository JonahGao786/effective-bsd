/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
# Positive integer dilations of Dirichlet and exponential series

The same sequence operation multiplies the Dirichlet series by d^(-s)
and replaces t by d*t in its associated exponential series.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

def dilate (d : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ := if d ∣ n then a (n / d) else 0

@[simp] theorem dilate_zero (d : ℕ) (a : ℕ → ℂ) : dilate d a 0 = a 0 := by simp [dilate]

theorem dilate_mul {d : ℕ} (hd : 0 < d) (a : ℕ → ℂ) (n : ℕ) :
    dilate d a (d*n) = a n := by
  simp [dilate, Nat.mul_div_cancel_left _ hd]

private theorem mul_inj {d : ℕ} (hd : 0 < d) : Function.Injective fun n => d*n :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h

theorem dilate_of_not_range {d n : ℕ} (a : ℕ → ℂ)
    (h : n ∉ Set.range (fun i => d*i)) : dilate d a n = 0 := by
  have hn : ¬ d ∣ n := fun ⟨i, hi⟩ => h ⟨i, hi.symm⟩
  simp [dilate, hn]

theorem hasSum_dilate_dirichlet {d : ℕ} (hd : 0 < d) {a : ℕ → ℂ} {s z : ℂ}
    (h : LSeriesHasSum a s z) : LSeriesHasSum (dilate d a) s ((d : ℂ)^(-s) * z) := by
  unfold LSeriesHasSum
  refine ((mul_inj hd).hasSum_iff ?_).mp ?_
  · intro n hn
    simp [LSeries.term, dilate_of_not_range a hn]
  · have he : LSeries.term (dilate d a) s ∘ (fun n => d*n) =
        fun n => (d : ℂ)^(-s) * LSeries.term a s n := by
      funext n
      by_cases hn : n = 0
      · simp [hn]
      rw [Function.comp_apply, LSeries.term_of_ne_zero (mul_ne_zero hd.ne' hn),
        LSeries.term_of_ne_zero hn, dilate_mul hd, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [he]
    exact HasSum.mul_left _ h

def expTerm (a : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  a n * (Real.exp (-(2 * Real.pi * (n : ℝ)) * t) : ℂ)

theorem hasSum_dilate_exp {d : ℕ} (hd : 0 < d) {a : ℕ → ℂ} {t : ℝ} {z : ℂ}
    (h : HasSum (expTerm a (d*t)) z) : HasSum (expTerm (dilate d a) t) z := by
  refine ((mul_inj hd).hasSum_iff ?_).mp ?_
  · intro n hn
    simp [expTerm, dilate_of_not_range a hn]
  · have he : expTerm (dilate d a) t ∘ (fun n => d*n) = expTerm a (d*t) := by
      funext n
      rw [Function.comp_apply, expTerm, expTerm, dilate_mul hd, Nat.cast_mul]
      rw [show -(2 * Real.pi * (d*n : ℝ)) * t = -(2 * Real.pi * n) * (d*t) by ring]
    rw [he]
    exact h

end EffectiveBSD.GoodEuler
