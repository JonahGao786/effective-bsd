/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Auxiliary inputs for using the moment theorem on a computable domain
of nonsingular models and with signed coefficient codes.
-/
import EffectiveBSD.B3.Moments

open EffectiveBSD.A3

namespace EffectiveBSD.B3

variable {α : Type} [Primcodable α]

theorem approx_signed {c : α → ℕ → ℕ × ℕ} (hc : Computable₂ c) :
    Approx (fun x : α × ℕ => ((((c x.1 x.2).1 : ℤ) - (c x.1 x.2).2 : ℤ) : ℂ)) := by
  refine ((Approx.ofNat (Computable.fst.comp hc)).sub
    (Approx.ofNat (Computable.snd.comp hc))).of_eq ?_
  intro x
  simp

theorem approx_moments_on {P : α → Prop} [DecidablePred P]
    {a : α → ℕ → ℂ} {H : α → ℕ} {C : ℕ}
    (hP : Computable (fun m => decide (P m)))
    (hA : Approx (fun x : α × ℕ => a x.1 x.2))
    (h0 : ∀ m, P m → a m 0 = 0)
    (ha : ∀ m, P m → ∀ n, ‖a m n‖ ≤ (n : ℝ)^C)
    (hH : Computable H)
    (hs : ∀ m, P m → ∀ t, 0 < t → t ≤ 1 → ‖series (a m) t‖ ≤ (H m : ℝ) * t) :
    Approx (fun x : α × ℕ => if P x.1 then moment (a x.1) x.2 else 0) := by
  let b := fun (m : α) (n : ℕ) => if P m then a m n else 0
  have hB : Approx (fun x : α × ℕ => b x.1 x.2) :=
    Approx.ite (p := fun x : α × ℕ => P x.1) (hP.comp .fst) hA Approx.zero
  have hb0 : ∀ m, b m 0 = 0 := by
    intro m
    by_cases hp : P m
    · simp [b, hp, h0 m hp]
    · simp [b, hp]
  have hb : ∀ m n, ‖b m n‖ ≤ (n : ℝ)^C := by
    intro m n
    by_cases hp : P m
    · simpa [b, hp] using ha m hp n
    · simp only [b, hp, ↓reduceIte, norm_zero]
      positivity
  have hb' : ∀ m t, 0 < t → t ≤ 1 → ‖series (b m) t‖ ≤ (H m : ℝ)*t := by
    intro m t ht ht'
    by_cases hp : P m
    · simpa [b, hp, series] using hs m hp t ht ht'
    · simp [b, hp, series]
      positivity
  refine (approx_moments hB hb0 hb hH hb').of_eq ?_
  intro x
  by_cases hp : P x.1 <;> simp [b, moment, series, hp]

theorem nonzero_moments_on {P : α → Prop} [DecidablePred P]
    {a : α → ℕ → ℂ} {H : α → ℕ} {C : ℕ}
    (hP : Computable (fun m => decide (P m)))
    (hA : Approx (fun x : α × ℕ => a x.1 x.2))
    (h0 : ∀ m, P m → a m 0 = 0)
    (ha : ∀ m, P m → ∀ n, ‖a m n‖ ≤ (n : ℝ)^C)
    (hH : Computable H)
    (hs : ∀ m, P m → ∀ t, 0 < t → t ≤ 1 → ‖series (a m) t‖ ≤ (H m : ℝ) * t) :
    ∃ T : (α × ℕ) → ℕ → Bool, Computable₂ T ∧
      ∀ m, P m → ∀ k, (∃ i, T (m,k) i = true) ↔ moment (a m) k ≠ 0 := by
  obtain ⟨T,hT,h⟩ := (approx_moments_on hP hA h0 ha hH hs).nonzero
  exact ⟨T,hT,fun m hp k => by simpa [hp] using h (m,k)⟩

end EffectiveBSD.B3
