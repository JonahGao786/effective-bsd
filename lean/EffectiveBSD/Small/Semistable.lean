/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Small.Rank
import EffectiveBSD.GoodEuler.SemistableRepair
import EffectiveBSD.GoodEuler.AtlasProfile

/-!
# Rank from the unquantified modularity theorem in the semistable case
-/

namespace EffectiveBSD.Small
open OAI.NumberTheory OAI.NumberTheory.RankCircuits
open XL.Classic RationalPoints GoodEuler Kummer

theorem modularAtMost_of_semistable (hmod : XL.Modularity)
    {m : Model} (he : (curve m).IsElliptic)
    (hs : ∀ p : Nat.Primes, primePolynomial (curve m) p ≠ 1) :
    ModularAtMost m (rawSize m) := by
  obtain ⟨A, ⟨N, hN⟩, hp⟩ := hmod _ he
  let _ := he
  have hx : LevelProfile m N := profile_of_strongAt hN hp
  exact ⟨A, N, hN, Nat.le_of_dvd (rawSize_pos m) (hx.dvd_of_nontrivial hs), hp⟩

theorem modularAtMost_of_rawSemistable (hmod : XL.Modularity)
    {m : Model} (he : (curve m).IsElliptic) (hs : rawSemistable m = true) :
    ModularAtMost m (rawSize m) := by
  obtain ⟨A, ⟨N, hN⟩, hp⟩ := hmod _ he
  let _ := he
  exact ⟨A, N, hN, level_le_of_rawSemistable hs hN hp, hp⟩

theorem computable_rank_semistable_family (bsd : BSD.MainStatement) (hmod : XL.Modularity)
    {α : Type} [Primcodable α] {F : α → Model} (hf : Computable F)
    (he : ∀ x, (curve (F x)).IsElliptic)
    (hs : ∀ x, ∀ p : Nat.Primes, primePolynomial (curve (F x)) p ≠ 1) :
    Computable fun x => Module.finrank ℤ (curve (F x)).toAffine.Point :=
  computable_rank_family bsd hf he (prim_rawSize.to_comp.comp hf)
    (fun x => modularAtMost_of_semistable hmod (he x) (hs x))

/-- A total algorithm with a checkable correctness domain. -/
theorem semistable_rank_algorithm (bsd : BSD.MainStatement) (hmod : XL.Modularity) :
    ∃ r : Model → ℕ, Computable r ∧ ∀ m, (curve m).IsElliptic → rawSemistable m = true →
      r m = Module.finrank ℤ (curve m).toAffine.Point := by
  have hf := prim_semistableRepair.to_comp
  have he := fun x => (semistableRepair_spec x).1
  refine ⟨_, computable_rank_family bsd hf he (prim_rawSize.to_comp.comp hf)
    (fun x => modularAtMost_of_rawSemistable hmod (he x) (semistableRepair_spec x).2), ?_⟩
  intro m hm hs
  rw [semistableRepair_of_valid hm hs]

end EffectiveBSD.Small
