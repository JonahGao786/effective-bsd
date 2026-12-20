/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Nonzero values of an approximable complex function admit a semidecision.
-/
import A3.Approx

namespace EffectiveBSD.A3

def RC.hit (r : RC) (n : ℕ) : Bool :=
  decide (r.1.2 * (n + 1) + (r.2 + 1) < r.1.1 * (n + 1))

theorem RC.comp_hit : Computable₂ RC.hit := by
  have hn : Computable (fun p : RC × ℕ => p.2 + 1) := nadd .snd (.const 1)
  have hr : Computable (fun p : RC × ℕ => p.1.2 + 1) := nadd (Computable.snd.comp .fst) (.const 1)
  exact nlt (nadd (nmul (Computable.snd.comp (Computable.fst.comp .fst)) hn) hr)
    (nmul (Computable.fst.comp (Computable.fst.comp .fst)) hn)

theorem RC.hit_iff (r : RC) (n : ℕ) : RC.hit r n = true ↔ 1 / ((n : ℝ) + 1) < RC.val r := by
  rw [RC.hit, decide_eq_true_eq, RC.val, div_lt_div_iff₀ (by positivity) (by positivity),
    one_mul, sub_mul, lt_sub_iff_add_lt']
  norm_cast

def RC.detect (r : RC) (n : ℕ) : Bool := RC.hit r n || RC.hit (RC.neg r) n

theorem comp_or {α : Type} [Primcodable α] {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable (fun x => f x || g x) :=
  (Primrec.dom_bool₂ (fun a b => a || b)).to_comp.comp hf hg

theorem RC.comp_detect : Computable₂ RC.detect :=
  comp_or RC.comp_hit (RC.comp_hit.comp (RC.comp_neg.comp .fst) .snd)

theorem RC.detect_iff (r : RC) (n : ℕ) :
    RC.detect r n = true ↔ 1 / ((n : ℝ) + 1) < |RC.val r| := by
  rw [RC.detect, Bool.or_eq_true, RC.hit_iff, RC.hit_iff, RC.val_neg, abs_eq_max_neg, lt_max_iff]

def CQ.detect (z : CQ) (n : ℕ) : Bool := RC.detect z.1 n || RC.detect z.2 n

theorem CQ.comp_detect : Computable₂ CQ.detect :=
  comp_or (RC.comp_detect.comp (Computable.fst.comp .fst) .snd) (RC.comp_detect.comp (Computable.snd.comp .fst) .snd)

theorem CQ.detect_iff (z : CQ) (n : ℕ) :
    CQ.detect z n = true ↔
      1 / ((n : ℝ) + 1) < |(CQ.val z).re| ∨ 1 / ((n : ℝ) + 1) < |(CQ.val z).im| := by
  rw [CQ.detect, Bool.or_eq_true, RC.detect_iff, RC.detect_iff]
  rfl

/-- The semidecision only compares products and sums of naturals. -/
theorem Approx.nonzero {α : Type} [Primcodable α] {f : α → ℂ} (hf : Approx f) :
    ∃ T : α → ℕ → Bool, Computable₂ T ∧ ∀ x, (∃ k, T x k = true) ↔ f x ≠ 0 := by
  obtain ⟨q, hq, he⟩ := hf
  refine ⟨fun x k => CQ.detect (q (x,k)) k, CQ.comp_detect.comp hq .snd, fun x => ?_⟩
  constructor
  · rintro ⟨k, hk⟩ hz
    have hb := he x k
    rw [hz, zero_sub, norm_neg] at hb
    rcases (CQ.detect_iff _ _).mp hk with hr | hi
    · exact (not_lt_of_ge ((Complex.abs_re_le_norm _).trans hb)) hr
    · exact (not_lt_of_ge ((Complex.abs_im_le_norm _).trans hb)) hi
  · intro hx
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / ‖f x‖)
    refine ⟨k, (CQ.detect_iff _ _).mpr ?_⟩
    by_contra! h
    have hc := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h.1 h.2)
    have hb := (norm_le_norm_sub_add (f x) (CQ.val (q (x,k)))).trans
      (add_le_add (he x k) hc)
    have hpos := norm_pos_iff.mpr hx
    rw [div_lt_iff₀ hpos] at hk
    have hlt : 3 / ((k : ℝ) + 1) < ‖f x‖ := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have h3 : 1 / ((k : ℝ) + 1) + (1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1)) =
        3 / ((k : ℝ) + 1) := by ring
    exact (not_lt_of_ge (hb.trans_eq h3)) hlt

end EffectiveBSD.A3
