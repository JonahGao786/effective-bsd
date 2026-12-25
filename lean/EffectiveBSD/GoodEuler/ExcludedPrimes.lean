/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.IntegralModel
import EffectiveBSD.GoodEuler.PrimeArithmetic
import Mathlib.Data.Finset.Sort

/-! A primitive recursive list of exactly the omitted primes. -/

namespace EffectiveBSD.GoodEuler

open ZCode RationalPoints

def rawSize (m : Model) : ℕ :=
  let a := trim (ZModel.delta (integralize m))
  a.1 + a.2

theorem prim_rawSize : Primrec rawSize := by
  have h := prim_trim.comp (ZModel.prim_delta.comp prim_integralize)
  exact Primrec.nat_add.comp (Primrec.fst.comp h) (Primrec.snd.comp h)

theorem rawSize_eq (m : Model) :
    rawSize m = (integerCurve (integralize m)).Δ.natAbs := by
  rw [← ZModel.val_delta]
  unfold rawSize trim val
  dsimp
  omega

/-- The executable version factors the input before sorting the distinct primes.
Primitive recursion follows from equality with a bounded scan. -/
def primeList (n : ℕ) : List ℕ := n.primeFactors.sort

theorem mem_primeList (n p : ℕ) :
    p ∈ primeList n ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0 := by
  rw [primeList, Finset.mem_sort, Nat.mem_primeFactors]

private def keeps (n p : ℕ) : Bool := primeTest p && dvdTest p n

private theorem prim_keeps : Primrec₂ keeps :=
  Primrec₂.mk (Primrec.and.comp (prim_primeTest.comp .snd)
    (prim_dvdTest.comp .snd .fst))

theorem primeList_eq (n : ℕ) :
    primeList n = (List.range (n+1)).filter (keeps n) := by
  refine n.primeFactors.sortedLT_sort.eq_of_mem_iff
    ((List.pairwise_lt_range.filter _).sortedLT) ?_
  intro p
  rw [Finset.mem_sort, Nat.mem_primeFactors, List.mem_filter, List.mem_range,
    keeps, Bool.and_eq_true_iff, primeTest_iff, dvdTest_iff]
  exact ⟨fun ⟨hp, hd, hn⟩ => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd),
    hp, hd⟩, fun ⟨hle, hp, hd⟩ => ⟨hp, hd, by have := hp.pos; omega⟩⟩

theorem prim_primeList : Primrec primeList := by
  have he : primeList = fun n => (List.range (n+1)).filter (keeps n) := funext primeList_eq
  rw [he]
  simp only [← List.filterMap_eq_filter]
  apply Primrec.listFilterMap (Primrec.list_range.comp Primrec.succ)
  simp only [Primrec₂, Option.guard]
  exact Primrec.ite (Primrec.eq.comp (prim_keeps.comp .fst .snd) (.const true))
    (Primrec.option_some.comp .snd) (.const none)

def omittedList (m : Model) : List ℕ := primeList (rawSize m)

theorem prim_omittedList : Primrec omittedList := prim_primeList.comp prim_rawSize

theorem omittedList_nodup (m : Model) : (omittedList m).Nodup :=
  (rawSize m).primeFactors.sort_nodup (· ≤ ·)

theorem mem_omittedList (m : Model) [(curve m).IsElliptic] (p : ℕ) :
    p ∈ omittedList m ↔ p.Prime ∧ excluded (integralize m) p = true := by
  have hn : (integerCurve (integralize m)).Δ.natAbs ≠ 0 :=
    (Int.natAbs_pos.mpr integralize_delta_ne).ne'
  rw [omittedList, mem_primeList, rawSize_eq, and_iff_left hn, excluded_iff]
  simpa only [Int.natAbs_natCast] using (and_congr_right fun _ =>
    (Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := (integerCurve (integralize m)).Δ))
    : p.Prime ∧ (p : ℤ).natAbs ∣ (integerCurve (integralize m)).Δ.natAbs ↔
      p.Prime ∧ (p : ℤ) ∣ (integerCurve (integralize m)).Δ)

def omittedPrimes (m : Model) : Finset Nat.Primes :=
  (omittedList m).toFinset.subtype Nat.Prime

theorem mem_omittedPrimes (m : Model) [(curve m).IsElliptic] (p : Nat.Primes) :
    p ∈ omittedPrimes m ↔ excluded (integralize m) p.val = true := by
  refine Iff.trans (Finset.mem_subtype (s := (omittedList m).toFinset)
    (p := Nat.Prime) (a := p)) ?_
  rw [List.mem_toFinset, mem_omittedList]
  exact and_iff_right p.property

end EffectiveBSD.GoodEuler
