/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Uniform arithmetic and finite summation of approximable functions.
-/
import A3.Approx
import Mathlib.Tactic.GCongr

namespace EffectiveBSD.A3.Approx

variable {α : Type} [Primcodable α] {f g : α → ℂ}

theorem add (hf : Approx f) (hg : Approx g) : Approx (fun x => f x + g x) := by
  obtain ⟨q, hq, h⟩ := hf
  obtain ⟨r, hr, h'⟩ := hg
  let t : α × ℕ → α × ℕ := fun x => (x.1, 2 * x.2 + 1)
  have ht : Computable t := Computable.fst.pair (nadd (nmul (.const 2) .snd) (.const 1))
  refine ⟨fun x => CQ.add (q (t x)) (r (t x)),
    CQ.comp_add.comp (hq.comp ht) (hr.comp ht), fun x k => ?_⟩
  rw [CQ.val_add, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add (h x (2 * k + 1)) (h' x (2 * k + 1))).trans ?_)
  push_cast
  exact le_of_eq (by field_simp; ring)

theorem sub (hf : Approx f) (hg : Approx g) : Approx (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem approx_bound {x y : ℂ} {n : ℕ} (h : ‖x - y‖ ≤ 1 / ((n : ℝ) + 1))
    {B : ℕ} (hx : ‖x‖ ≤ (B : ℝ)) : ‖y‖ ≤ ((B + 1 : ℕ) : ℝ) := by
  push_cast
  have h' : ‖y - x‖ ≤ 1 := by rw [norm_sub_rev]; exact h.trans (precision_le_one _)
  exact (norm_le_norm_sub_add y x).trans ((add_le_add h' hx).trans_eq (add_comm _ _))

theorem mul (hf : Approx f) (hg : Approx g) : Approx (fun x => f x * g x) := by
  obtain ⟨B, hB, bf⟩ := hf.bound
  obtain ⟨D, hD, bg⟩ := hg.bound
  obtain ⟨q, hq, h⟩ := hf
  obtain ⟨r, hr, h'⟩ := hg
  have hnum : Computable (fun x : α × ℕ => B x.1 + 1 + D x.1) :=
    nadd (nadd (hB.comp .fst) (.const 1)) (hD.comp .fst)
  have hden : Computable (fun x : α × ℕ => x.2 + 1) := nadd .snd (.const 1)
  refine of_limit (of_code (CQ.comp_mul.comp hq hr)) hnum hden
    (fun x => Nat.succ_pos _) ?_ (fun x m => ⟨(B x + 1 + D x) * (m + 1), Nat.le_succ _⟩)
  intro x n
  rw [CQ.val_mul]
  have hb := approx_bound (h x n) (bf x)
  have he : f x * g x - CQ.val (q (x, n)) * CQ.val (r (x, n)) =
      CQ.val (q (x, n)) * (g x - CQ.val (r (x, n))) +
        (f x - CQ.val (q (x, n))) * g x := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul hb (h' x n) (norm_nonneg _) (by positivity))
    (mul_le_mul (h x n) (bg x) (norm_nonneg _) (by positivity))).trans ?_
  push_cast
  exact le_of_eq (by ring)

theorem divNat (hf : Approx f) {n : α → ℕ} (hn : Computable n) :
    Approx (fun x => f x / (n x : ℂ)) := by
  simpa only [div_eq_mul_inv] using hf.mul (invNat hn)

theorem error_pow {x y : ℂ} {B : ℝ} (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ n * B ^ n * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : x ^ (n+1) - y ^ (n+1) = (x ^ n - y ^ n) * x + y ^ n * (x - y) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have hB0 : 0 ≤ B := le_trans zero_le_one hB
    have hpow : ‖y‖ ^ n ≤ B ^ (n+1) :=
      (pow_le_pow_left₀ (norm_nonneg y) hy n).trans (pow_le_pow_right₀ hB (Nat.le_succ _))
    refine (add_le_add (mul_le_mul ih hx (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem pow (hf : Approx f) {n : α → ℕ} (hn : Computable n) :
    Approx (fun x => f x ^ n x) := by
  obtain ⟨B, hB, bf⟩ := hf.bound
  obtain ⟨q, hq, h⟩ := hf
  let C := fun x => n x * (B x + 1) ^ n x
  have hC : Computable C := nmul hn (npow (nadd hB (.const 1)) hn)
  have hden : Computable (fun x : α × ℕ => x.2 + 1) := nadd .snd (.const 1)
  refine of_limit (of_code (CQ.comp_pow.comp hq (hn.comp .fst))) (hC.comp .fst) hden
    (fun x => Nat.succ_pos _) ?_ (fun x m => ⟨C x * (m + 1), Nat.le_succ _⟩)
  intro x k
  rw [CQ.val_pow]
  have hb := approx_bound (h x k) (bf x)
  have hB1 : 1 ≤ ((B x + 1 : ℕ) : ℝ) := by simp
  have hx : ‖f x‖ ≤ ((B x + 1 : ℕ) : ℝ) := (bf x).trans (by simp)
  refine (error_pow hB1 hx hb (n x)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h x k) (by positivity)).trans ?_
  simp only [C]
  push_cast
  exact le_of_eq (by ring)

theorem sum_range {G : α × ℕ → ℂ} (hG : Approx G) {n : α → ℕ} (hn : Computable n) :
    Approx (fun x => ∑ i ∈ Finset.range (n x), G (x, i)) := by
  obtain ⟨q, hq, h⟩ := hG
  let m : α × ℕ → ℕ := fun x => n x.1 * (x.2 + 1)
  have hm : Computable m := nmul (hn.comp .fst) (nadd .snd (.const 1))
  let r := fun z : (α × ℕ) × ℕ => q ((z.1.1, z.2), m z.1)
  have hr : Computable r := hq.comp (((Computable.fst.comp .fst).pair .snd).pair (hm.comp .fst))
  refine ⟨fun x => CQ.fold CQ.add (CQ.ofNat 0) (fun i => r (x, i)) (n x.1),
    CQ.comp_fold CQ.comp_add hr (hn.comp .fst), fun x k => ?_⟩
  rw [CQ.val_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.range (n x)) fun i _ =>
    h (x, i) (m (x, k))).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [m]
  push_cast
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact le_add_of_nonneg_right zero_le_one

end EffectiveBSD.A3.Approx
