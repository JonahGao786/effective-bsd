/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Dovetailing the central nonvanishing test and the triangle search.
-/
import A3.Center
import Family386.Semidecision

namespace EffectiveBSD

open OAI.NumberTheory

/-- Applying the uniform test to every squarefree part also gives a direct
proof without the class-by-class central vanishing theorem. Only the central
criterion is used, with no higher derivative or full rank assertion. -/
theorem computable_congruent_of_central_criterion
    (h : ∀ d : ℕ, 0 < d → Squarefree d → ∃ L : ℂ → ℂ,
      EllipticRank.IsLFunction (congruentCurve d) L ∧ (CongruentNumber d ↔ L 1 = 0)) :
    ComputablePred CongruentNumber := by
  obtain ⟨test, hc, hs⟩ := A3.semidecision
  let neg : ℕ → ℕ → Bool := fun n i => if n = 0 then true else test (squarefreePart n) i
  have hneg : Computable₂ neg :=
    A3.nite (p := fun x : ℕ × ℕ => x.1 = 0) (A3.neqNat .fst (.const 0)) (.const true)
      (hc.comp (primrec_squarefreePart.to_comp.comp .fst) .snd)
  have hi : ∀ n, (∃ i, neg n i = true) ↔ ¬ CongruentNumber n := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [neg, not_congruent_zero]
    have hpos := Nat.pos_of_ne_zero hn
    have hsq := squarefree_squarefreePart hpos
    obtain ⟨L, hL, hcrit⟩ := h _ (squarefreePart_pos hpos) hsq
    rw [congruent_iff_squarefreePart, hcrit]
    simpa only [neg, hn, ↓reduceIte] using hs _ hsq L hL
  exact computable_congruent_of_negative
    ⟨fun n i h' => (hi n).mp ⟨i, h'⟩, fun n => (hi n).mpr⟩ hneg

theorem computable_congruent_direct_of_bsd (bsd : BSD.MainStatement) :
    ComputablePred CongruentNumber := by
  refine computable_congruent_of_central_criterion (fun d hd _ => ?_)
  obtain ⟨L, hL, _⟩ := (bsd _ (congruentCurve_isElliptic hd)).1
  exact ⟨L, hL, congruent_iff_central bsd hd hL⟩

theorem exists_centralExclusion :
    ∃ test : ℕ → ℕ → Bool, Computable₂ test ∧ CentralExclusion test := by
  obtain ⟨test, hc, hs⟩ := A3.semidecision
  exact ⟨test, hc, fun d _ hsq _ F hF => hs d hsq F hF⟩

theorem computable_congruent_of_bsd (bsd : OAI.NumberTheory.BSD.MainStatement) :
    ComputablePred CongruentNumber := by
  obtain ⟨test, hc, ht⟩ := exists_centralExclusion
  exact computable_congruent_of_centralExclusion bsd hc ht

end EffectiveBSD
