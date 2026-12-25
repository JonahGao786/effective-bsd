/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
The Fourier evaluation algorithm, uniform in both the parameter and
the evaluation point on the log scale.
-/
import EffectiveBSD.B3.Series
import A3.Elementary

open EffectiveBSD.A3

namespace EffectiveBSD.B3

variable {α : Type} [Primcodable α]

theorem comp_major (C : ℕ) {R : α → ℕ} (hR : Computable R) :
    Computable (fun x => major C (R x)) :=
  nmul (.const (2 * (C+4).factorial)) (npow (npow (.const 3) hR) (.const (C+3)))

theorem approx_kernel {n : α → ℕ} (hn : Computable n) {x : α → ℝ}
    (hx : Approx (fun m => (x m : ℂ))) :
    Approx (fun m => (kernel (n m) (x m) : ℂ)) := by
  have h := ((((Approx.constNat 2).mul Approx.pi).mul
    ((Approx.ofNat hn).add Approx.one)).mul hx.exp).neg.exp
  simpa [kernel, arg] using h

theorem approx_series_exp {a : α → ℕ → ℂ} {C : ℕ}
    (hA : Approx (fun x : α × ℕ => a x.1 x.2)) (h0 : ∀ m, a m 0 = 0)
    (ha : ∀ m n, ‖a m n‖ ≤ (n : ℝ)^C) {x : α → ℝ} (hx : Approx (fun m => (x m : ℂ))) :
    Approx (fun m => series (a m) (Real.exp (x m))) := by
  obtain ⟨R,hR,hb⟩ := hx.bound
  have hm : Computable (fun p : (α × ℕ) × ℕ => p.1.1) := Computable.fst.comp .fst
  have hs : Approx (fun p : (α × ℕ) × ℕ => term (a p.1.1) p.2 (x p.1.1)) :=
    (hA.comp (hm.pair (nadd .snd (.const 1)))).mul (approx_kernel .snd (hx.comp hm))
  have hG := Approx.sum_range hs (Computable.snd (α := α) (β := ℕ))
  have hden : Computable (fun x : α × ℕ => x.2+1) := nadd .snd (.const 1)
  refine Approx.of_limit hG ((comp_major C hR).comp .fst) hden
    (fun _ => Nat.succ_pos _) (fun m n => ?_) (fun m k => ?_)
  · have h := hb m
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at h
    push_cast
    exact series_tail (h0 m) (ha m) h.1 n
  · exact ⟨major C (R m) * (k+1), Nat.le_succ _⟩

end EffectiveBSD.B3
