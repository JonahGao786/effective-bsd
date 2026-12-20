/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A rapidly convergent rational enclosure of π via Machin's identity. The
rounding step keeps the size of the argument in the later Taylor sum linear
in the requested precision.
-/
import Executable.Round
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

open Filter Topology Finset

namespace EffectiveBSD.Executable

def angle (x : ℚ) (s : ℕ) : ℚ :=
  ∑ i ∈ range (2*s), (-1 : ℚ)^i * (x^(2*i+1) / ((2*i+1 : ℕ) : ℚ))

theorem angle_err {x : ℚ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1/4) (s : ℕ) :
    |Real.arctan x - (angle x s : ℝ)| ≤ (step s : ℝ) := by
  have h : 0 ≤ (x : ℝ) := by exact_mod_cast h₀
  have h' : (x : ℝ) ≤ 1/4 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr h₁
  have hx : ‖(x : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h]; linarith
  let f := fun i : ℕ => (x : ℝ)^(2*i+1) / ((2*i+1 : ℕ) : ℝ)
  have hanti : Antitone f := by
    intro a b hab
    dsimp only [f]
    exact div_le_div₀ (by positivity)
      (pow_le_pow_of_le_one h (by linarith : (x : ℝ) ≤ 1) (by omega))
      (by positivity) (by exact_mod_cast (show 2*a+1 ≤ 2*b+1 by omega))
  have ht : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * f i)
      atTop (𝓝 (Real.arctan x)) := by
    simpa only [f, mul_div_assoc] using (Real.hasSum_arctan hx).tendsto_sum_nat
  have hL := hanti.alternating_series_le_tendsto ht s
  have hU := hanti.tendsto_le_alternating_series ht s
  rw [sum_range_succ, show (-1 : ℝ) ^ (2*s) = 1 by simp, one_mul] at hU
  have ha : (angle x s : ℝ) = ∑ i ∈ range (2*s), (-1 : ℝ)^i * f i := by
    simp [angle, f]
  rw [ha, abs_of_nonneg (sub_nonneg.mpr hL)]
  refine (sub_le_iff_le_add'.mpr hU).trans ?_
  refine (div_le_self (by positivity : 0 ≤ (x:ℝ)^(2*(2*s)+1))
    (show (1 : ℝ) ≤ ((2*(2*s)+1:ℕ) : ℝ) by exact_mod_cast Nat.succ_pos _)).trans ?_
  simp only [step, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  exact (pow_le_pow_of_le_one h (by linarith : (x : ℝ) ≤ 1)
    (show s ≤ 2*(2*s)+1 by omega)).trans (pow_le_pow_left₀ h h' s)

def rawPi (s : ℕ) : ℚ := 16 * angle (5:ℚ)⁻¹ s - 4 * angle (239:ℚ)⁻¹ s

theorem rawPi_err (s : ℕ) : |Real.pi - (rawPi s : ℝ)| ≤ 20 * (step s : ℝ) := by
  have h := angle_err (x := (5:ℚ)⁻¹) (by norm_num) (by norm_num) s
  have h' := angle_err (x := (239:ℚ)⁻¹) (by norm_num) (by norm_num) s
  rw [Rat.cast_inv, Rat.cast_ofNat, abs_le] at h h'
  simp only [rawPi, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
  rw [abs_le]
  constructor <;> linarith [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]

def piApprox (s : ℕ) : ℚ := max 0 (min 4 (snap (rawPi s) s))

theorem piApprox_bounds (s : ℕ) : 0 ≤ (piApprox s : ℝ) ∧ (piApprox s : ℝ) ≤ 4 := by
  simp [piApprox]

theorem piApprox_err (s : ℕ) : |Real.pi - (piApprox s : ℝ)| ≤ 21 * (step s : ℝ) := by
  have e := rawPi_err s
  have e' : |(rawPi s : ℝ) - (snap (rawPi s) s : ℝ)| ≤ (step s : ℝ) := by
    exact_mod_cast snap_err (rawPi s) s
  rw [abs_le] at e e'
  unfold piApprox
  push_cast
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    exact max_le (by linarith [Real.pi_pos]) (min_le_of_right_le (by linarith))
  · rw [sub_le_comm]
    exact le_max_of_le_right (le_min (by linarith [Real.pi_lt_four]) (by linarith))

end EffectiveBSD.Executable
