/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Nonvanishing tests in the argument order required by the rank search.
-/
import EffectiveBSD.B3.Domain

open EffectiveBSD.A3

namespace EffectiveBSD.B3

variable {α : Type} [Primcodable α]

/-- Reassociate the parameter, derivative order and approximation index. -/
theorem order_test {F : α → ℕ → ℂ} (hF : Approx (fun z : α × ℕ => F z.1 z.2)) :
    ∃ V : α → ℕ × ℕ → Bool, Computable₂ V ∧
      ∀ m, {k : ℕ | ∃ i, V m (k,i) = true} = {k : ℕ | F m k ≠ 0} := by
  obtain ⟨T,hT,h⟩ := hF.nonzero
  exact ⟨fun m p => T (m,p.1) p.2,
    hT.comp (Computable.fst.pair (Computable.fst.comp .snd)) (Computable.snd.comp .snd),
    fun m => Set.ext fun k => h (m,k)⟩

/-- Restrict the specification to a decidable class of admissible models.
The analytic order may be defined by the least nonzero moment. -/
theorem moment_order_test_on {P : α → Prop} [DecidablePred P]
    {a : α → ℕ → ℂ} {H : α → ℕ} {C : ℕ}
    (hP : Computable (fun m => decide (P m)))
    (hA : Approx (fun x : α × ℕ => a x.1 x.2))
    (h0 : ∀ m, P m → a m 0 = 0)
    (ha : ∀ m, P m → ∀ n, ‖a m n‖ ≤ (n : ℝ)^C)
    (hH : Computable H)
    (hs : ∀ m, P m → ∀ t, 0 < t → t ≤ 1 → ‖series (a m) t‖ ≤ (H m : ℝ) * t) :
    ∃ V : α → ℕ × ℕ → Bool, Computable₂ V ∧
      ∀ m, P m → {k : ℕ | ∃ i, V m (k,i) = true} = {k : ℕ | moment (a m) k ≠ 0} := by
  obtain ⟨V,hV,h⟩ := order_test (F := fun m k => if P m then moment (a m) k else 0)
    (approx_moments_on hP hA h0 ha hH hs)
  exact ⟨V,hV,fun m hp => by simpa only [hp, ↓reduceIte] using h m⟩

end EffectiveBSD.B3
