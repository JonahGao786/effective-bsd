/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A geometric majorant and an effective square cutoff on the integer lattice.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

namespace EffectiveBSD.A3

abbrev Lattice := ℤ × ℤ

def length (p : Lattice) : ℕ := p.1.natAbs + p.2.natAbs

def square (n : ℕ) : Finset Lattice :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

noncomputable def weight (p : Lattice) : ℝ := ((1 : ℝ) / 2) ^ length p

theorem weight_nonneg (p : Lattice) : 0 ≤ weight p := by unfold weight; positivity

theorem weight_le_one (p : Lattice) : weight p ≤ 1 :=
  pow_le_one₀ (by norm_num : 0 ≤ (1 : ℝ) / 2) (by norm_num)

theorem hasSum_axis :
    HasSum (fun n : ℤ => ((1 : ℝ) / 2) ^ n.natAbs) 3 := by
  have hg : HasSum (fun i : ℕ => ((1 : ℝ) / 2) ^ i) 2 := by
    convert! hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) using 1
    norm_num
  rw [show (3 : ℝ) = 2 + 1 by norm_num]
  apply HasSum.of_nat_of_neg_add_one
  · simpa using hg
  · have h := hg.mul_right ((1 : ℝ) / 2)
    convert! h using 1
    norm_num

theorem hasSum_weight : HasSum weight 9 := by
  let f := fun n : ℤ => ((1 : ℝ) / 2) ^ n.natAbs
  have hy : HasSum f 3 := hasSum_axis
  have hn : 0 ≤ f := fun n => by dsimp [f]; positivity
  have hs := hy.summable.mul_of_nonneg hy.summable hn hn
  have hsum := hy.summable.tsum_mul_tsum hy.summable hs
  rw [hy.tsum_eq, show (3 : ℝ) * 3 = 9 by norm_num] at hsum
  have h : weight = fun p : Lattice => f p.1 * f p.2 := by
    funext p
    exact pow_add _ _ _
  rw [h, hsum]
  exact hs.hasSum

theorem length_outside {p : Lattice} {n : ℕ} (h : p ∉ square n) : n < length p := by
  simp only [square, mem_product, Finset.mem_Icc] at h
  unfold length
  omega

theorem summable_weight_sq : Summable (fun p => weight p ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) hasSum_weight.summable
  rw [pow_two]
  exact mul_le_of_le_one_right (weight_nonneg _) (weight_le_one _)

theorem summable_of_weight_sq {f : Lattice → ℂ} {B : ℝ}
    (hb : ∀ p, ‖f p‖ ≤ B * weight p ^ 2) : Summable f :=
  (summable_weight_sq.mul_left B).of_norm_bounded hb

theorem norm_of_outside_sum {f : Lattice → ℂ} (hf : Summable f) {n : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ p, p ∉ square n → ‖f p‖ ≤ C * weight p) :
    ‖(∑' p, f p) - ∑ p ∈ square n, f p‖ ≤ C * 9 := by
  let g := fun p => if p ∈ square n then f p else 0
  have hg : Summable g :=
    summable_of_ne_finset_zero (s := square n) fun p hp => by simp [g, hp]
  have hgs : ∑' p, g p = ∑ p ∈ square n, f p := by
    rw [tsum_eq_sum (s := square n) (fun p hp => show g p = 0 by simp [g, hp])]
    exact sum_congr rfl (fun p hp => by simp [g, hp])
  have hmajor : ∀ p, ‖f p - g p‖ ≤ C * weight p := by
    intro p
    by_cases hp : p ∈ square n
    · simpa [g, hp] using mul_nonneg hC (weight_nonneg p)
    · simpa [g, hp] using h p hp
  have hm := hasSum_weight.summable.mul_left C
  have hd : Summable (fun p => ‖f p - g p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor hm
  rw [← hgs, ← hf.tsum_sub hg]
  refine (norm_tsum_le_tsum_norm hd).trans ((hd.tsum_le_tsum hmajor hm).trans ?_)
  rw [tsum_mul_left, hasSum_weight.tsum_eq]

/-- Summing outside the square costs at most 9 B 2⁻ⁿ. -/
theorem lattice_tail {f : Lattice → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, ‖f p‖ ≤ B * weight p ^ 2) (n : ℕ) :
    ‖(∑' p, f p) - ∑ p ∈ square n, f p‖ ≤ (9 * B) / (2 : ℝ) ^ n := by
  let C : ℝ := B * ((1 : ℝ) / 2) ^ n
  have hC : 0 ≤ C := by unfold C; positivity
  refine (norm_of_outside_sum (summable_of_weight_sq hb) hC (fun p hp => ?_)).trans ?_
  · have hw : weight p ≤ ((1 : ℝ) / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (length_outside hp).le
    refine (hb p).trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hB) (weight_nonneg _)
  · unfold C
    rw [div_pow, one_pow]
    exact le_of_eq (by ring)

theorem sum_shift (n : ℕ) (f : ℤ → ℂ) :
    ∑ i ∈ Finset.range (2*n+1), f ((i : ℤ) - n) =
      ∑ i ∈ Finset.Icc (-(n : ℤ)) n, f i := by
  refine Finset.sum_bij (fun i _ => (i : ℤ) - n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i hi j hj h
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨(i + n).toNat, by rw [Finset.mem_range]; omega, by omega⟩

theorem sum_square (n : ℕ) (f : Lattice → ℂ) :
    ∑ i ∈ Finset.range (2*n+1), ∑ j ∈ Finset.range (2*n+1), f ((i : ℤ) - n, (j : ℤ) - n) =
      ∑ p ∈ square n, f p := by
  rw [square, Finset.sum_product]
  rw [← sum_shift n (fun i => ∑ j ∈ Finset.Icc (-(n : ℤ)) n, f (i,j))]
  exact Finset.sum_congr rfl fun i _ => sum_shift n (fun j => f ((i : ℤ) - n, j))

end EffectiveBSD.A3
