/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
An explicit uniform Riemann rule for Lipschitz functions on symmetric intervals.
-/
import EffectiveBSD.B3.Box
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set Finset MeasureTheory intervalIntegral

namespace EffectiveBSD.B3

theorem Box.interval {R B : ℝ} {f : ℝ → ℂ} (hf : Box R B f)
    {a b : ℝ} (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    IntervalIntegrable f volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab
    (hf.continuousOn.mono (Icc_subset_Icc ha hb))

theorem Box.segment {R B : ℝ} {f : ℝ → ℂ} (hf : Box R B f)
    {a b : ℝ} (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    ‖(∫ x in a..b, f x) - ((b-a : ℝ) : ℂ) * f a‖ ≤ B * (b-a)^2 := by
  have hseg : ∀ x ∈ uIoc a b, ‖f x - f a‖ ≤ B * (b-a) := by
    rw [uIoc_of_le hab]
    intro x hx
    have hmem : x ∈ Icc (-R) R := ⟨ha.trans hx.1.le, hx.2.trans hb⟩
    refine (hf.lip x hmem a ⟨ha,hab.trans hb⟩).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) hf.nonneg
  rw [← Complex.real_smul, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub (hf.interval ha hab hb) intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hseg).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  exact le_of_eq (by ring)

noncomputable def width (R n : ℕ) : ℝ := 2 * R / ((n : ℝ) + 1)

noncomputable def sample (R n j : ℕ) : ℝ := -(R : ℝ) + j * width R n

noncomputable def riemann (f : ℝ → ℂ) (R n : ℕ) : ℂ :=
  (width R n : ℂ) * ∑ j ∈ range (n+1), f (sample R n j)

theorem width_nonneg (R n : ℕ) : 0 ≤ width R n := by unfold width; positivity

theorem sample_mono (R n : ℕ) : Monotone (sample R n) := by
  intro i j h
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (width_nonneg R n)) _

theorem sample_zero (R n : ℕ) : sample R n 0 = -(R : ℝ) := by simp [sample]

theorem sample_end (R n : ℕ) : sample R n (n+1) = (R : ℝ) := by
  unfold sample width
  push_cast
  field_simp
  ring

theorem sample_sub (R n j : ℕ) : sample R n (j+1) - sample R n j = width R n := by
  unfold sample
  push_cast
  ring

theorem sample_bounds (R n : ℕ) {j : ℕ} (hj : j < n + 1) :
    -(R : ℝ) ≤ sample R n j ∧ sample R n j ≤ sample R n (j+1) ∧ sample R n (j+1) ≤ (R : ℝ) := by
  have hlo := sample_mono R n (Nat.zero_le j)
  have hhi := sample_mono R n (show j+1 ≤ n+1 from hj)
  rw [sample_zero] at hlo
  rw [sample_end] at hhi
  exact ⟨hlo,sample_mono R n (Nat.le_succ _),hhi⟩

theorem riemann_error {f : ℝ → ℂ} {R : ℕ} {B : ℝ} (hf : Box R B f) (n : ℕ) :
    ‖(∫ x in -(R : ℝ)..R, f x) - riemann f R n‖ ≤ B * (2 * R)^2 / ((n : ℝ)+1) := by
  have hseg : ∀ j < n+1, IntervalIntegrable f volume (sample R n j) (sample R n (j+1)) := by
    intro j hj
    obtain ⟨h1,h2,h3⟩ := sample_bounds R n hj
    exact hf.interval h1 h2 h3
  have hid := sum_integral_adjacent_intervals hseg
  rw [sample_zero, sample_end] at hid
  rw [← hid, riemann, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hs : ∀ j ∈ range (n+1),
      ‖(∫ x in sample R n j..sample R n (j+1), f x) - (width R n : ℂ) * f (sample R n j)‖ ≤
        B * width R n ^ 2 := by
    intro j hj
    obtain ⟨h1,h2,h3⟩ := sample_bounds R n (mem_range.mp hj)
    simpa only [sample_sub] using hf.segment h1 h2 h3
  refine (sum_le_sum hs).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, width]
  push_cast
  exact le_of_eq (by field_simp)

end EffectiveBSD.B3
