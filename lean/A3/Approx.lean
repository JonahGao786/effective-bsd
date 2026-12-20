/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A complex-valued function is approximable here if a single Turing-computable
function produces Gaussian rationals to every requested precision.
-/
import A3.Complex

open Filter Topology

namespace EffectiveBSD.A3

variable {α β : Type} [Primcodable α] [Primcodable β]

def Approx (f : α → ℂ) : Prop :=
  ∃ q : α × ℕ → CQ, Computable q ∧
    ∀ x : α, ∀ k : ℕ, ‖f x - CQ.val (q (x, k))‖ ≤ 1 / ((k : ℝ) + 1)

namespace Approx

variable {f g : α → ℂ}

theorem of_code {c : α → CQ} (hc : Computable c) :
    Approx (fun x => CQ.val (c x)) :=
  ⟨fun x => c x.1, hc.comp .fst, fun _ _ => by rw [sub_self, norm_zero]; positivity⟩

theorem of_eq (hf : Approx f) (h : ∀ x, f x = g x) : Approx g := funext h ▸ hf

theorem comp {u : β → α} (hf : Approx f) (hu : Computable u) :
    Approx (fun x => f (u x)) := by
  obtain ⟨q, hq, h⟩ := hf
  exact ⟨fun x => q (u x.1, x.2), hq.comp ((hu.comp .fst).pair .snd), fun x k => h (u x) k⟩

theorem ofNat {n : α → ℕ} (hn : Computable n) : Approx (fun x => (n x : ℂ)) :=
  (of_code (CQ.comp_ofNat.comp hn)).of_eq fun _ => CQ.val_ofNat _

theorem constNat (n : ℕ) : Approx (fun _ : α => (n : ℂ)) := ofNat (.const n)

theorem zero : Approx (fun _ : α => (0 : ℂ)) := by simpa using (constNat (α := α) 0)

theorem one : Approx (fun _ : α => (1 : ℂ)) := by simpa using (constNat (α := α) 1)

theorem imag : Approx (fun _ : α => Complex.I) :=
  (of_code (.const CQ.imag)).of_eq fun _ => CQ.val_imag

theorem invNat {n : α → ℕ} (hn : Computable n) : Approx (fun x => (n x : ℂ)⁻¹) :=
  (of_code (CQ.comp_invNat.comp hn)).of_eq fun _ => CQ.val_invNat _

theorem neg (hf : Approx f) : Approx (fun x => -f x) := by
  obtain ⟨q, hq, h⟩ := hf
  refine ⟨fun x => CQ.neg (q x), CQ.comp_neg.comp hq, fun x k => ?_⟩
  rw [CQ.val_neg, neg_sub_neg, norm_sub_rev]
  exact h x k

theorem ite {p : α → Prop} [DecidablePred p] (hp : Computable (fun x => decide (p x)))
    (hf : Approx f) (hg : Approx g) : Approx (fun x => if p x then f x else g x) := by
  obtain ⟨q, hq, h⟩ := hf
  obtain ⟨r, hr, h'⟩ := hg
  refine ⟨fun x => if p x.1 then q x else r x,
    nite (p := fun x : α × ℕ => p x.1) (hp.comp .fst) hq hr, fun x k => ?_⟩
  by_cases hx : p x
  · simpa only [hx, ↓reduceIte] using h x k
  · simpa only [hx, ↓reduceIte] using h' x k

theorem precision_le_one (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 :=
  div_le_self (by norm_num) (by simp)

theorem bound (hf : Approx f) : ∃ B : α → ℕ, Computable B ∧ ∀ x, ‖f x‖ ≤ (B x : ℝ) := by
  obtain ⟨q, hq, h⟩ := hf
  refine ⟨fun x => 1 + CQ.size (q (x, 0)),
    nadd (.const 1) (CQ.comp_size.comp (hq.comp (Computable.id.pair (.const 0)))), fun x => ?_⟩
  push_cast
  calc
    ‖f x‖ ≤ ‖f x - CQ.val (q (x, 0))‖ + ‖CQ.val (q (x, 0))‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add ((h x 0).trans (precision_le_one 0)) (CQ.val_le_size _)

/-- Combine a computable family of approximations with a rational error bound.
Only pointwise convergence is needed. A uniform search obtains a suitable cutoff. -/
theorem of_limit {G : α × ℕ → ℂ} (hG : Approx G) {a b : α × ℕ → ℕ}
    (ha : Computable a) (hb : Computable b) (hbpos : ∀ x, 0 < b x)
    (herr : ∀ x n, ‖f x - G (x, n)‖ ≤ (a (x, n) : ℝ) / (b (x, n) : ℝ))
    (hsmall : ∀ x m, ∃ n, a (x, n) * (m + 1) ≤ b (x, n)) : Approx f := by
  let p : (α × ℕ) → ℕ → Bool := fun x n =>
    decide (a (x.1, n) * (2 * x.2 + 2) ≤ b (x.1, n))
  have hp : Computable₂ p := by
    have hu : Computable (fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) := (Computable.fst.comp .fst).pair .snd
    have hv : Computable (fun q : (α × ℕ) × ℕ => 2 * q.1.2 + 2) :=
      nadd (nmul (.const 2) (Computable.snd.comp .fst)) (.const 2)
    exact nle (nmul (ha.comp hu) hv) (hb.comp hu)
  obtain ⟨t, ht, ht'⟩ := select_bool hp (fun x => by
    obtain ⟨n, hn⟩ := hsmall x.1 (2 * x.2 + 1)
    exact ⟨n, decide_eq_true hn⟩)
  obtain ⟨q, hq, hq'⟩ := hG
  refine ⟨fun x => q ((x.1, t x), 2 * x.2 + 1),
    hq.comp ((Computable.fst.pair ht).pair (nadd (nmul (.const 2) .snd) (.const 1))), ?_⟩
  intro x k
  set n := t (x, k)
  have hn : a (x, n) * (2 * k + 2) ≤ b (x, n) := of_decide_eq_true (ht' (x, k))
  have hle : (a (x, n) : ℝ) / (b (x, n) : ℝ) ≤ 1 / (2 * (k : ℝ) + 2) := by
    have hpos : 0 < (b (x, n) : ℝ) := by exact_mod_cast hbpos (x, n)
    rw [div_le_div_iff₀ hpos (by positivity), one_mul]
    exact_mod_cast hn
  refine (norm_sub_le_norm_sub_add_norm_sub (f x) (G (x, n)) _).trans
    ((add_le_add ((herr x n).trans hle) (hq' (x, n) (2 * k + 1))).trans ?_)
  push_cast
  rw [show 2 * (k : ℝ) + 1 + 1 = 2 * (k : ℝ) + 2 by ring]
  exact le_of_eq (by field_simp; ring)

theorem small_of_tendsto {a b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (h : Tendsto (fun n => (a n : ℝ) / (b n : ℝ)) atTop (𝓝 0)) (m : ℕ) :
    ∃ n, a n * (m + 1) ≤ b n := by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ)))).exists
  have hpos : (0 : ℝ) < b n := by exact_mod_cast hb n
  change (a n : ℝ) / (b n : ℝ) < 1 / (m + 1 : ℝ) at hn
  rw [div_lt_div_iff₀ hpos (by positivity), one_mul] at hn
  exact ⟨n, by exact_mod_cast hn.le⟩

end Approx
end EffectiveBSD.A3
