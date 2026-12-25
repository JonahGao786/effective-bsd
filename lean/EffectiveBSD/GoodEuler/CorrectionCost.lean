/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.ExcludedPrimes

/-! An effective scale factor for the entire omitted-prime correction. -/

namespace EffectiveBSD.GoodEuler

open RationalPoints

theorem rawSize_pos (m : Model) [(curve m).IsElliptic] : 0 < rawSize m := by
  rw [rawSize_eq]
  exact Int.natAbs_pos.mpr integralize_delta_ne

theorem excluded_iff_dvd_rawSize (m : Model) (p : ℕ) :
    excluded (integralize m) p = true ↔ p ∣ rawSize m := by
  rw [excluded_iff, rawSize_eq]
  simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs
    (a := (p : ℤ)) (b := (integerCurve (integralize m)).Δ)).symm

def localCost (p : ℕ) : ℕ := 1 + p^3 + p^5

def correctionCost (m : Model) : ℕ := ((omittedList m).map localCost).prod

theorem prim_localCost : Primrec localCost :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (.const 1) (prim_nat_pow.comp .id (.const 3)))
    (prim_nat_pow.comp .id (.const 5))

theorem prim_correctionCost : Primrec correctionCost := by
  have hm : Primrec₂ fun (_ : Model) (z : ℕ × ℕ) => localCost z.1 * z.2 :=
    Primrec₂.mk (Primrec.nat_mul.comp (prim_localCost.comp (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd))
  refine (Primrec.list_foldr prim_omittedList (.const 1) hm).of_eq ?_
  intro m
  unfold correctionCost
  induction omittedList m with
  | nil => rfl
  | cons p l ih => simp [ih]

theorem correctionCost_eq (m : Model) :
    correctionCost m = ∏ p ∈ omittedPrimes m, localCost p.val := by
  have hp : ∀ p ∈ (omittedList m).toFinset, Nat.Prime p := by
    intro p h
    exact ((mem_primeList _ _).mp (List.mem_toFinset.mp h)).1
  exact (List.prod_toFinset localCost (omittedList_nodup m)).symm.trans
    (Finset.prod_subtype_of_mem localCost hp).symm

end EffectiveBSD.GoodEuler
