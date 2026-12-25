/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.ModularLevel
import EffectiveBSD.GoodEuler.SemistableLevel
import OAI.NumberTheory.RankCircuits.XL.Modularity

/-!
# The scale of every completion for a certified semistable equation

The level in the completed functional equation is the primitive recursive
radical of the raw discriminant. We use the pinned modularity proposition
without a separate conductor formula or a level bound.
-/

namespace EffectiveBSD.GoodEuler

open RationalPoints OAI.NumberTheory.RankCircuits

theorem hasLevel_iff_rawRadical (modular : XL.Modularity)
    (m : Model) [(curve m).IsElliptic] (hs : rawSemistable m = true) (N : ℕ) :
    HasLevel (curve m) N ↔ N = rawRadical m := by
  obtain ⟨A, ⟨M,hA⟩, hp⟩ := modular (curve m) inferInstance
  have hp' : ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p := hp
  have hm := strongAt_hasLevel hA hp'
  rw [← level_eq_rawRadical hs hA hp']
  exact ⟨fun h => h.unique hm, fun e => e.symm ▸ hm⟩

theorem completion_scale_of_rawSemistable (modular : XL.Modularity)
    (m : Model) [(curve m).IsElliptic] (hs : rawSemistable m = true) {L Λ : ℂ → ℂ}
    (h : HW.IsCompletion (curve m) L Λ) (s : ℂ) (hσ : 0 < s.re) :
    Λ s = (rawRadical m : ℂ) ^ (s/2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s := by
  obtain ⟨hl,hΛ,⟨N,hn,hscale⟩,w,hw,hfe⟩ := h
  have hn' : HasLevel (curve m) N := ⟨w,L,Λ,hl,hΛ,hn,hscale,hw,hfe⟩
  rw [← (hasLevel_iff_rawRadical modular m hs N).mp hn']
  exact hscale s hσ

theorem prim_completion_level (modular : XL.Modularity) :
    ∃ f : Model → ℕ, Primrec f ∧ ∀ m : Model, (curve m).IsElliptic →
      rawSemistable m = true → ∀ N, HasLevel (curve m) N ↔ N = f m :=
  ⟨rawRadical, prim_rawRadical, fun m _ hs => hasLevel_iff_rawRadical modular m hs⟩

end EffectiveBSD.GoodEuler
