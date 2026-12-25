/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform bound for the Fourier sum and its transform

A fourth-order elementary exponential estimate suffices when all coefficients
are bounded by the square of their index. This also gives a summable majorant
for the finite Euler-factor deletion argument.
-/

namespace EffectiveBSD.Small

open Filter Topology

noncomputable section

def term (a : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  a n * (Real.exp (-(2 * Real.pi * (n : ℝ)) * t) : ℂ)

def series (a : ℕ → ℂ) (t : ℝ) : ℂ := ∑' n, term a t n

def Quadratic (a : ℕ → ℂ) : Prop := ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ)^2

def SmallAtZero (a : ℕ → ℂ) (H : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ‖series a t‖ ≤ H * t^2

private def w (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma weight : HasSum (fun n : ℕ => w n - w (n+1)) 1 := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr ?_) _).mpr ?_
  · unfold w
    gcongr
    exact Nat.le_succ _
  · simp_rw [Finset.sum_range_sub']
    have h : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [show w 0 = 1 by simp [w]] using tendsto_const_nhds (x := w 0) |>.sub h

private lemma exp_four {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 24 / x^4 := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have h := Real.pow_div_factorial_le_exp x hx.le 4
  norm_num [Nat.factorial] at h
  linarith

variable {a : ℕ → ℂ} {t : ℝ}

private lemma term_le (ha : Quadratic a) (ht : 0 < t) (n : ℕ) :
    ‖term a t n‖ ≤ (144 / t^4) * (w n - w (n+1)) := by
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  by_cases hn : n = 0
  · subst n
    have h : a 0 = 0 := norm_le_zero_iff.mp (by simpa using ha 0)
    norm_num [h, w]
    positivity
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have ht' : Real.exp (-(2 * Real.pi * (n : ℝ)) * t) ≤ Real.exp (-((n : ℝ) * t)) := by
    rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hn0.le
      (by linarith [Real.two_le_pi])) ht.le
  have hw : w n - w (n+1) = 1 / (((n : ℝ)+1)*((n : ℝ)+2)) := by
    unfold w
    push_cast
    field_simp
    ring
  rw [hw]
  refine (mul_le_mul (ha n) (ht'.trans (exp_four (mul_pos hn0 ht)))
    (Real.exp_pos _).le (sq_nonneg _)).trans ?_
  field_simp
  nlinarith [sq_nonneg ((n : ℝ)-1)]

theorem summable (ha : Quadratic a) (ht : 0 < t) : Summable (term a t) :=
  Summable.of_norm_bounded (weight.mul_left (144 / t^4)).summable (term_le ha ht)

theorem series_le (ha : Quadratic a) (ht : 0 < t) :
    ‖series a t‖ ≤ 144 / t^4 := by
  simpa only [series, mul_one] using tsum_of_norm_bounded
    (weight.mul_left (144 / t^4)) (term_le ha ht)

theorem small_of_transform (ha : Quadratic a) {N : ℕ} (hN : 0 < N)
    (h : ∀ t : ℝ, 0 < t →
      ‖series a (1 / (N * t))‖ = (N : ℝ) * t^2 * ‖series a t‖) :
    SmallAtZero a (144 * (N : ℝ)^3) := by
  intro t ht
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) * t^2 by positivity)
  rw [← h t ht]
  exact (series_le ha (show 0 < 1 / ((N : ℝ) * t) by positivity)).trans (le_of_eq (by
    field_simp))

end

end EffectiveBSD.Small
