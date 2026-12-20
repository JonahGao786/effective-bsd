/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A sharper truncation error for the two lattice series in the numerical
implementation. It is independent of the computable selection proof.
-/
import A3.Center
import Mathlib.Analysis.Real.Pi.Bounds

open ZInQ.Contrib.HeckeFE Real Finset

namespace EffectiveBSD.A3

theorem outside_axis (n : ℕ) (x : ℤ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : x < -(n : ℤ) ∨ (n : ℤ) < x) :
    (n : ℝ) ^ 2 ≤ ((x : ℝ) + a) ^ 2 := by
  rcases hx with hx | hx
  · have h : (x : ℝ) + 1 ≤ -(n : ℝ) := by exact_mod_cast (show x+1 ≤ -(n : ℤ) by omega)
    rw [← neg_sq ((x : ℝ) + a)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · have h : (n : ℝ) < x := by exact_mod_cast hx
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem outside_exp (m i j n : ℕ) (p : Lattice) (hp : p ∉ square n) :
    Real.exp (-π * gq (shift m i) (shift m j) p) ≤
      16 / (2 : ℝ) ^ (2*n^2) * weight p := by
  set q := gq (shift m i) (shift m j) p
  have hq : 0 ≤ q := gq_nonneg _ _ _
  have hlen : (length p : ℝ) ≤ q + 4 := by
    have hi := axis_length p.1 (shift_bounds m i).1 (shift_bounds m i).2
    have hj := axis_length p.2 (shift_bounds m j).1 (shift_bounds m j).2
    simp only [length, Nat.cast_add, q, gq]
    linarith
  have hn : (n : ℝ)^2 ≤ q := by
    simp only [square, mem_product, Finset.mem_Icc] at hp
    by_cases hx : p.1 < -(n : ℤ) ∨ (n : ℤ) < p.1
    · exact (outside_axis n p.1 (shift_bounds m i).1 (shift_bounds m i).2 hx).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · have hy : p.2 < -(n : ℤ) ∨ (n : ℤ) < p.2 := by omega
      exact (outside_axis n p.2 (shift_bounds m j).1 (shift_bounds m j).2 hy).trans
        (le_add_of_nonneg_left (sq_nonneg _))
  have ht : ((2*n^2 + length p - 4 : ℕ) : ℝ) ≤ π*q := by
    by_cases h : 4 ≤ 2*n^2 + length p
    · rw [Nat.cast_sub h]
      push_cast
      linarith [mul_le_mul_of_nonneg_right pi_gt_three.le hq]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
      exact mul_nonneg pi_pos.le hq
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow : (2 : ℝ) ^ (2*n^2 + length p - 4) ≤ Real.exp (π*q) := by
    refine (pow_le_pow_left₀ (by norm_num) h2 _).trans ?_
    rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
    exact ht
  have hpow' : (2 : ℝ) ^ (2*n^2) * 2 ^ length p ≤ 16 * Real.exp (π*q) := by
    rw [← pow_add]
    refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 2*n^2 + length p ≤ 4 + (2*n^2 + length p - 4) by omega)).trans ?_
    rw [pow_add]
    exact mul_le_mul (by norm_num) hpow (by positivity) (by norm_num)
  rw [neg_mul, Real.exp_neg, ← one_div]
  calc
    _ ≤ 16 / ((2 : ℝ) ^ (2*n^2) * 2 ^ length p) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hpow'
    _ = _ := by rw [weight, div_pow, one_pow]; ring

theorem outside_radial (m i j n : ℕ) (p : Lattice) (hp : p ∉ square n) :
    ‖radial (shift m i) (shift m j) p‖ ≤
      16 * ((m : ℝ) + 1) / 2 ^ (2*n^2) * weight p := by
  rw [norm_radial]
  refine (mul_le_mul (norm_over_gq_le m i j p) (outside_exp m i j n p hp)
    (Real.exp_pos _).le (by positivity)).trans ?_
  exact le_of_eq (by ring)

noncomputable def finiteBlock (m i j n : ℕ) : ℂ :=
  (∑ p ∈ square n, radial (shift m i) (shift m j) p) +
    ∑ p ∈ square n, dualTerm (shift m i) (shift m j) p

theorem finiteBlock_error (m i j n : ℕ) :
    ‖(π : ℂ) * gaussLambda (shift m i) (shift m j) 1 - finiteBlock m i j n‖ ≤
      144 * ((m : ℝ) + 2) / 2 ^ (2*n^2) := by
  have hr := norm_of_outside_sum (summable_of_weight_sq (radial_decay m i j))
    (by positivity) (outside_radial m i j n)
  have hd : ∀ p, p ∉ square n → ‖dualTerm (shift m i) (shift m j) p‖ ≤
      16 / 2 ^ (2*n^2) * weight p := by
    intro p hp
    rw [dualTerm, norm_mul, norm_mul, norm_neg, Complex.norm_I, norm_ech, one_mul, one_mul]
    simpa using outside_radial 0 0 0 n p hp
  have hs := norm_of_outside_sum
    (summable_of_weight_sq (dualTerm_decay (shift m i) (shift m j))) (by positivity) hd
  rw [gaussLambda_central, finiteBlock, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hr hs).trans_eq (by ring))

theorem norm_coeff {d : ℕ} (hsq : Squarefree d) (i j : ℕ) :
    ‖coeff d i j‖ ≤ (1 : ℝ) / 4 := by
  have hu : ∀ t, ‖unitOf t‖ ≤ 1 := by
    intro t
    unfold unitOf
    split_ifs <;> simp
  have hu' : ∀ t, ‖localU d t‖ ≤ 1 := by
    intro t
    rw [localU]
    split
    · rw [← val_evenCode, evenCode]
      split <;> simpa [val_unitCode] using hu t
    · exact hu _
  have hJ : ‖CQ.val (symbolCode (i ^ 2 + j ^ 2) (oddBase d))‖ ≤ 1 := by
    rw [val_symbolCode _ (oddBase_sq hsq)]
    rcases jacobiSym.trichotomy ((i ^ 2 + j ^ 2 : ℕ) : ℤ) (oddBase d) with h|h|h <;> rw [h] <;> simp
  rw [coeff, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  exact mul_le_of_le_one_right (by norm_num)
    ((mul_le_of_le_one_left (norm_nonneg _) hJ).trans (hu' _))

noncomputable def finiteValue (d n : ℕ) : ℂ :=
  (∑ i ∈ Finset.range (modulus d), ∑ j ∈ Finset.range (modulus d),
    coeff d i j * finiteBlock (modulus d - 1) i j n) / (modulus d : ℂ)

/-- The cutoff in the optional interval implementation. -/
theorem finiteValue_error {d : ℕ} (hsq : Squarefree d) (n : ℕ) :
    ‖value d - finiteValue d n‖ ≤
      36 * (modulus d : ℝ) * ((modulus d : ℝ) + 1) / 2 ^ (2*n^2) := by
  let M := modulus d
  have hM : 0 < M := Nat.pos_of_ne_zero (modulus_ne_zero hsq)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  let e := 36 * ((M : ℝ) + 1) / 2 ^ (2*n^2)
  have h : ∀ i j, ‖block d i j - coeff d i j * finiteBlock (M-1) i j n‖ ≤ e := by
    intro i j
    rw [block, ← mul_sub, norm_mul]
    refine (mul_le_mul (norm_coeff hsq i j) (finiteBlock_error (M-1) i j n)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [Nat.cast_sub hM]
    unfold e
    push_cast
    exact le_of_eq (by ring)
  have hh : ∀ i, ‖(∑ j ∈ range M, block d i j) -
      ∑ j ∈ range M, coeff d i j * finiteBlock (M-1) i j n‖ ≤ M * e := by
    intro i
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => h i j)).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [value, finiteValue, ← sub_div, norm_div, Complex.norm_natCast, scaledValue,
    ← sum_sub_distrib]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (sum_le_sum (fun i _ => hh i))) hM'.le).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  change ((M : ℝ) * (M * e)) / M ≤ 36 * (M : ℝ) * (M + 1) / 2 ^ (2*n^2)
  rw [mul_div_cancel_left₀ _ hM'.ne']
  unfold e
  exact le_of_eq (by ring)

open ZInQ OAI.NumberTheory.EllipticRank

/-- The sharp analytic truncation bound for the specified Euler product.
Any rounding error in a finite implementation is an additional quantity. -/
theorem central_truncation {d : ℕ} (hsq : Squarefree d) {F : ℂ → ℂ}
    (hF : IsLFunction (shortCurve (-(d : ℚ) ^ 2)) F) (n : ℕ) :
    ‖F 1 - finiteValue d n‖ ≤
      36 * (modulus d : ℝ) * ((modulus d : ℝ) + 1) / 2 ^ (2*n^2) := by
  rw [← value_eq hsq hF]
  exact finiteValue_error hsq n

end EffectiveBSD.A3
