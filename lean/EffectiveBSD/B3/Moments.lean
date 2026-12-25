/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Uniform Turing computability of all logarithmic moments. The model
parameter and the order k are both inputs to the approximating machine.
-/
import EffectiveBSD.B3.ApproxSeries
import EffectiveBSD.B3.Quadrature
import EffectiveBSD.B3.Tails
import A3.Detect

open EffectiveBSD.A3

namespace EffectiveBSD.B3

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem comp_cap (C : ℕ) {R k : α → ℕ} (hR : Computable R) (hk : Computable k) :
    Computable (fun x => cap C (R x) (k x)) :=
  nmul (nmul (.const 2) (npow (.const 3) hR))
    (nmul (nmul (.const 2) (comp_major C hR))
      (nmul (nadd hk (.const 1)) (npow (nadd hR (.const 1)) hk)))

theorem comp_budget (C : ℕ) {H k : α → ℕ} (hH : Computable H) (hk : Computable k) :
    Computable (fun x => budget C (H x) (k x)) :=
  nmul (nadd hH (.const (2*(C+4).factorial))) (nfac hk)

theorem approx_lift {a : α → ℕ → ℂ} {C : ℕ}
    (hA : Approx (fun x : α × ℕ => a x.1 x.2)) (h0 : ∀ m, a m 0 = 0)
    (ha : ∀ m n, ‖a m n‖ ≤ (n : ℝ)^C) {m : β → α} {k : β → ℕ} {x : β → ℝ}
    (hm : Computable m) (hk : Computable k) (hx : Approx (fun z => (x z : ℂ))) :
    Approx (fun z => lift (a (m z)) (k z) (x z)) := by
  have h' : Approx (fun q : β × ℕ => a (m q.1) q.2) := hA.comp ((hm.comp .fst).pair .snd)
  have hs := approx_series_exp (a := fun z => a (m z)) h'
    (fun z => h0 (m z)) (fun z => ha (m z)) hx
  have he : Approx (fun z => (Real.exp (x z) : ℂ)) := by
    simpa only [Complex.ofReal_exp] using hx.exp
  exact he.mul (hs.mul (hx.pow hk))

theorem approx_compact {a : α → ℕ → ℂ} {C : ℕ}
    (hA : Approx (fun x : α × ℕ => a x.1 x.2)) (h0 : ∀ m, a m 0 = 0)
    (ha : ∀ m n, ‖a m n‖ ≤ (n : ℝ)^C) {m : β → α} {R k : β → ℕ}
    (hm : Computable m) (hR : Computable R) (hk : Computable k) :
    Approx (fun z => ∫ u in -(R z : ℝ)..R z, lift (a (m z)) (k z) u) := by
  refine approx_interval hR (comp_cap C hR hk)
    (fun z => lift_box (h0 (m z)) (ha (m z)) (R z) (k z)) ?_
  have ht : Computable (fun p : (β × ℕ) × ℕ => p.1.1) := Computable.fst.comp .fst
  exact approx_lift hA h0 ha (hm.comp ht) (hk.comp ht)
    (approx_sample (hR.comp ht) (Computable.snd.comp .fst) .snd)

/-- The log moment can be approximated uniformly in the parameter and
the order. The constant in the small-t bound is allowed to depend
computably on the parameter. -/
theorem approx_moments {a : α → ℕ → ℂ} {H : α → ℕ} {C : ℕ}
    (hA : Approx (fun x : α × ℕ => a x.1 x.2))
    (h0 : ∀ m, a m 0 = 0)
    (ha : ∀ m n, ‖a m n‖ ≤ (n : ℝ)^C)
    (hH : Computable H)
    (hsmall : ∀ m t, 0 < t → t ≤ 1 → ‖series (a m) t‖ ≤ (H m : ℝ) * t) :
    Approx (fun x : α × ℕ => moment (a x.1) x.2) := by
  have hm : Computable (fun p : (α × ℕ) × ℕ => p.1.1) := Computable.fst.comp .fst
  have hk : Computable (fun p : (α × ℕ) × ℕ => p.1.2) := Computable.snd.comp .fst
  have hG := approx_compact hA h0 ha hm .snd hk
  refine Approx.of_limit hG (comp_budget C (hH.comp hm) hk) (npow (.const 2) .snd)
    (fun _ => by positivity) (fun x n => ?_) (fun x k => ?_)
  · push_cast
    exact moment_tail (h0 x.1) (ha x.1) (hsmall x.1) x.2 n
  · exact ⟨budget C (H x.1) x.2 * (k+1), Nat.lt_two_pow_self.le⟩

/-- Uniform semidecision of nonzero moments. -/
theorem nonzero_moments {a : α → ℕ → ℂ} {H : α → ℕ} {C : ℕ}
    (hA : Approx (fun x : α × ℕ => a x.1 x.2))
    (h0 : ∀ m, a m 0 = 0)
    (ha : ∀ m n, ‖a m n‖ ≤ (n : ℝ)^C)
    (hH : Computable H)
    (hsmall : ∀ m t, 0 < t → t ≤ 1 → ‖series (a m) t‖ ≤ (H m : ℝ) * t) :
    ∃ T : (α × ℕ) → ℕ → Bool, Computable₂ T ∧
      ∀ x, (∃ i, T x i = true) ↔ moment (a x.1) x.2 ≠ 0 :=
  (approx_moments hA h0 ha hH hsmall).nonzero

end EffectiveBSD.B3
