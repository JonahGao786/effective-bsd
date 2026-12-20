/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Explicit geometric domination of the integrated theta kernels at the central point.
-/
import A3.Geometric
import A1.Dual

open Real ZInQ.Contrib.HeckeFE

namespace EffectiveBSD.A3

/-- A shift in [0,1) with denominator m+1. -/
noncomputable def shift (m j : ℕ) : ℝ :=
  ((j % (m + 1) : ℕ) : ℝ) / ((m : ℝ) + 1)

def scaled (m j : ℕ) (x : ℤ) : ℤ :=
  ((m : ℤ) + 1) * x + ((j % (m + 1) : ℕ) : ℤ)

def latticeNorm (m i j : ℕ) (p : Lattice) : ℕ :=
  (scaled m i p.1).natAbs ^ 2 + (scaled m j p.2).natAbs ^ 2

theorem shift_bounds (m j : ℕ) : 0 ≤ shift m j ∧ shift m j < 1 := by
  unfold shift
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  exact_mod_cast Nat.mod_lt j (Nat.succ_pos m)

@[simp] theorem shift_zero (m : ℕ) : shift m 0 = 0 := by simp [shift]

theorem scaled_cast (m j : ℕ) (x : ℤ) :
    (scaled m j x : ℝ) = ((m : ℝ) + 1) * ((x : ℝ) + shift m j) := by
  unfold scaled shift
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]
  field_simp

theorem latticeNorm_cast (m i j : ℕ) (p : Lattice) :
    (latticeNorm m i j p : ℝ) =
      ((m : ℝ) + 1) ^ 2 * gq (shift m i) (shift m j) p := by
  simp only [latticeNorm, Nat.cast_add, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs,
    sq_abs, scaled_cast, gq]
  ring

theorem norm_over_gq_le (m i j : ℕ) (p : Lattice) :
    ‖gz (shift m i) (shift m j) p‖ / gq (shift m i) (shift m j) p ≤ (m : ℝ) + 1 := by
  set r := ‖gz (shift m i) (shift m j) p‖
  have hr : 0 ≤ r := norm_nonneg _
  rw [gq_eq_norm_sq]
  by_cases hz : r = 0
  · simp [hz]
    positivity
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hn := latticeNorm_cast m i j p
  rw [gq_eq_norm_sq, ← mul_pow] at hn
  have hn' : 0 < (latticeNorm m i j p : ℝ) := by rw [hn]; positivity
  have hpos : 0 < latticeNorm m i j p := by exact_mod_cast hn'
  have h1 : 1 ≤ (latticeNorm m i j p : ℝ) := by exact_mod_cast hpos
  rw [hn] at h1
  have hR : 1 ≤ ((m : ℝ) + 1) * r := by
    have h0 : 0 ≤ ((m : ℝ) + 1) * r := by positivity
    nlinarith
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hR hr]

theorem axis_length (x : ℤ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    (x.natAbs : ℝ) ≤ ((x : ℝ) + a)^2 + 2 := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg ((x : ℝ) + a + 1 / 2)]
  · nlinarith [sq_nonneg ((x : ℝ) + a - 1 / 2)]

theorem exp_decay (m i j : ℕ) (p : Lattice) :
    Real.exp (-π * gq (shift m i) (shift m j) p) ≤ 256 * weight p ^ 2 := by
  set q := gq (shift m i) (shift m j) p
  have hq : 0 ≤ q := gq_nonneg _ _ _
  have hlen : (length p : ℝ) ≤ q + 4 := by
    have hi := axis_length p.1 (shift_bounds m i).1 (shift_bounds m i).2
    have hj := axis_length p.2 (shift_bounds m j).1 (shift_bounds m j).2
    simp only [length, Nat.cast_add, q, gq]
    linarith
  have hsub : (((length p - 4 : ℕ)) : ℝ) ≤ q := by
    by_cases h : 4 ≤ length p
    · rw [Nat.cast_sub h]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
      exact hq
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow : (2 : ℝ) ^ (2 * (length p - 4)) ≤ Real.exp (π * q) := by
    refine (pow_le_pow_left₀ (by norm_num) h2 _).trans ?_
    rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
    push_cast
    exact mul_le_mul two_le_pi hsub (by positivity) pi_pos.le
  have hpow' : ((2 : ℝ) ^ length p) ^ 2 ≤ 256 * Real.exp (π * q) := by
    rw [← pow_mul]
    refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show length p * 2 ≤ 8 + 2 * (length p - 4) by omega)).trans ?_
    rw [pow_add]
    exact mul_le_mul (by norm_num) hpow (by positivity) (by norm_num)
  unfold weight
  rw [neg_mul, Real.exp_neg, div_pow, one_pow, div_pow, one_pow, ← mul_div_assoc, mul_one]
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hpow'

/-- Integrated radial term multiplied by π. The zero term is interpreted as zero. -/
noncomputable def radial (a b : ℝ) (p : Lattice) : ℂ :=
  gz a b p / (gq a b p : ℂ) * (Real.exp (-π * gq a b p) : ℂ)

theorem norm_radial (a b : ℝ) (p : Lattice) :
    ‖radial a b p‖ = ‖gz a b p‖ / gq a b p * Real.exp (-π * gq a b p) := by
  rw [radial, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (gq_nonneg _ _ _), abs_of_pos (Real.exp_pos _)]

theorem radial_decay (m i j : ℕ) (p : Lattice) :
    ‖radial (shift m i) (shift m j) p‖ ≤ 256 * ((m : ℝ) + 1) * weight p ^ 2 := by
  rw [norm_radial]
  refine (mul_le_mul (norm_over_gq_le m i j p) (exp_decay m i j p)
    (Real.exp_pos _).le (by positivity)).trans ?_
  exact le_of_eq (by ring)

noncomputable def dualTerm (a b : ℝ) (p : Lattice) : ℂ :=
  -Complex.I * ech a b p * radial 0 0 p

theorem dualTerm_decay (a b : ℝ) (p : Lattice) :
    ‖dualTerm a b p‖ ≤ 256 * weight p ^ 2 := by
  rw [dualTerm, norm_mul, norm_mul, norm_neg, Complex.norm_I, norm_ech, one_mul, one_mul]
  simpa using radial_decay 0 0 0 p

end EffectiveBSD.A3
