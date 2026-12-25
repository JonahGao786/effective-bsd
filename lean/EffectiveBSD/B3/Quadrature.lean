/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Turning the Riemann estimates into uniform computability statements.
-/
import EffectiveBSD.B3.Riemann

open EffectiveBSD.A3

namespace EffectiveBSD.B3

variable {α : Type} [Primcodable α]

theorem approx_width {R n : α → ℕ} (hR : Computable R) (hn : Computable n) :
    Approx (fun x => (width (R x) (n x) : ℂ)) := by
  refine ((Approx.ofNat (nmul (.const 2) hR)).divNat (nadd hn (.const 1))).of_eq ?_
  intro x
  simp [width]

theorem approx_sample {R n j : α → ℕ} (hR : Computable R) (hn : Computable n) (hj : Computable j) :
    Approx (fun x => (sample (R x) (n x) (j x) : ℂ)) := by
  refine ((Approx.ofNat hR).neg.add ((Approx.ofNat hj).mul (approx_width hR hn))).of_eq ?_
  intro x
  simp [sample]

theorem approx_interval {R B : α → ℕ} {f : α → ℝ → ℂ}
    (hR : Computable R) (hB : Computable B)
    (hf : ∀ x, Box (R x) (B x) (f x))
    (hgrid : Approx (fun q : (α × ℕ) × ℕ => f q.1.1 (sample (R q.1.1) q.1.2 q.2))) :
    Approx (fun x => ∫ u in -(R x : ℝ)..R x, f x u) := by
  have hG : Approx (fun x : α × ℕ => riemann (f x.1) (R x.1) x.2) :=
    (approx_width (hR.comp .fst) .snd).mul (Approx.sum_range hgrid (nadd .snd (.const 1)))
  have hN : Computable (fun x : α × ℕ => B x.1 * (2 * R x.1)^2) :=
    nmul (hB.comp .fst) (npow (nmul (.const 2) (hR.comp .fst)) (.const 2))
  have hD : Computable (fun x : α × ℕ => x.2+1) := nadd .snd (.const 1)
  refine Approx.of_limit hG hN hD (fun _ => Nat.succ_pos _) (fun x j => ?_) (fun x k => ?_)
  · push_cast
    exact riemann_error (hf x) j
  · exact ⟨B x * (2 * R x)^2 * (k+1), Nat.le_succ _⟩

end EffectiveBSD.B3
