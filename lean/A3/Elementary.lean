/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Leibniz enclosures of π and Taylor enclosures of arbitrary complex exponentials.
-/
import A3.Arithmetic
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Complex.Exponential

open Filter Topology Finset

namespace EffectiveBSD.A3.Approx

private theorem pi_error_real (n : ℕ) :
    |Real.pi / 4 - ∑ i ∈ range (2 * n), (-1 : ℝ) ^ i * ((2 * i + 1 : ℝ)⁻¹)| ≤
      1 / ((4 * n + 1 : ℕ) : ℝ) := by
  let f := fun i : ℕ => ((2 * i + 1 : ℝ)⁻¹)
  have hanti : Antitone f := by
    intro a b hab
    dsimp only [f]
    gcongr
  have ht : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * f i) atTop (𝓝 (Real.pi / 4)) := by
    simpa only [f, div_eq_mul_inv] using Real.tendsto_sum_pi_div_four
  have hL := hanti.alternating_series_le_tendsto ht n
  have hU := hanti.tendsto_le_alternating_series ht n
  rw [sum_range_succ, show (-1 : ℝ) ^ (2 * n) = 1 by simp, one_mul] at hU
  rw [abs_of_nonneg (sub_nonneg.mpr hL)]
  refine (sub_le_iff_le_add'.mpr hU).trans ?_
  simp only [f, one_div]
  push_cast
  exact le_of_eq (by ring)

private theorem pi_error (n : ℕ) :
    ‖((Real.pi / 4 : ℝ) : ℂ) -
      ∑ i ∈ range (2 * n), (-1 : ℂ) ^ i / ((2 * i + 1 : ℕ) : ℂ)‖ ≤
      1 / ((4 * n + 1 : ℕ) : ℝ) := by
  have he : (∑ i ∈ range (2 * n), (-1 : ℂ) ^ i / ((2 * i + 1 : ℕ) : ℂ)) =
      ((∑ i ∈ range (2 * n), (-1 : ℝ) ^ i * ((2 * i + 1 : ℝ)⁻¹) : ℝ) : ℂ) := by
    push_cast
    simp only [div_eq_mul_inv]
  rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact pi_error_real n

variable {α : Type} [Primcodable α]

theorem pi_div_four : Approx (fun _ : α => ((Real.pi / 4 : ℝ) : ℂ)) := by
  have hterms : Approx (fun x : (α × ℕ) × ℕ =>
      (-1 : ℂ) ^ x.2 / ((2 * x.2 + 1 : ℕ) : ℂ)) :=
    (one.neg.pow .snd).divNat (nadd (nmul (.const 2) .snd) (.const 1))
  have hsum := sum_range hterms (nmul (.const 2) (Computable.snd (α := α) (β := ℕ)))
  have ha : Computable (fun _ : α × ℕ => (1 : ℕ)) := .const 1
  have hb : Computable (fun x : α × ℕ => 4 * x.2 + 1) :=
    nadd (nmul (.const 4) .snd) (.const 1)
  refine of_limit hsum ha hb (fun _ => Nat.succ_pos _) (fun x n => ?_) (fun x m => ?_)
  · simpa only [Nat.cast_one] using pi_error n
  · exact ⟨m, by omega⟩

theorem pi : Approx (fun _ : α => (Real.pi : ℂ)) := by
  refine ((constNat 4).mul pi_div_four).of_eq ?_
  intro x
  push_cast
  ring

theorem exp {f : α → ℂ} (hf : Approx f) : Approx (fun x => Complex.exp (f x)) := by
  obtain ⟨B, hB, hbound⟩ := hf.bound
  let N := fun x : α × ℕ => 2 * B x.1 + x.2
  have hN : Computable N := nadd (nmul (.const 2) (hB.comp .fst)) .snd
  have hterm : Approx (fun p : (α × ℕ) × ℕ =>
      f p.1.1 ^ p.2 / (p.2.factorial : ℂ)) :=
    ((hf.comp (Computable.fst.comp .fst)).pow .snd).divNat (nfac .snd)
  have hsum := sum_range hterm hN
  let a := fun x : α × ℕ => 2 * B x.1 ^ N x
  let b := fun x : α × ℕ => (N x).factorial
  have ha : Computable a := nmul (.const 2) (npow (hB.comp .fst) hN)
  have hb : Computable b := nfac hN
  refine of_limit hsum ha hb (fun x => Nat.factorial_pos _) ?_ ?_
  · intro x n
    have h : ‖f x‖ / ((N (x, n)).succ : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      simp only [N]
      push_cast
      linarith [hbound x, Nat.cast_nonneg (α := ℝ) n]
    refine (Complex.exp_bound' h).trans ?_
    simp only [a, b, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    rw [mul_comm _ 2, ← mul_div_assoc]
    gcongr
    exact hbound x
  · intro x m
    apply small_of_tendsto (a := fun n => a (x,n)) (b := fun n => b (x,n))
      (fun _ => Nat.factorial_pos _) _ m
    have ht : Tendsto (fun n => N (x,n)) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_left n (2 * B x)) tendsto_id
    have hl := ((Real.summable_pow_div_factorial (B x)).tendsto_atTop_zero.comp ht).const_mul 2
    simpa only [a, b, Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      mul_div_assoc, mul_zero] using hl

end EffectiveBSD.A3.Approx
