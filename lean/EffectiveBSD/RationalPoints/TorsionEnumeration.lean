/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.RationalPoints.DirectCandidates
import Mathlib.Data.Set.Card

/-!
# An exact rational torsion list with no repeated points

Use the unshifted integral coefficients, their exact cubic masses, square
denominators, and equality of points. The resulting list length computes
the order of the rational torsion subgroup.
-/

namespace EffectiveBSD.RationalPoints

open Torsion GoodEuler WeierstrassCurve

/-- Bound in the original input before denominator clearing. -/
def torsionBound (m : Model) : ℕ := denominator m ^ 2 * Direct.limit m

theorem prim_torsionBound : Primrec torsionBound :=
  Primrec.nat_mul.comp (prim_nat_pow.comp prim_denominator (.const 2)) Direct.prim_limit

theorem torsion_bound {m : Model} [(curve m).IsElliptic] {x y : ℚ}
    {hp : (curve m).toAffine.Nonsingular x y}
    (ht : ∃ n : ℕ, 0 < n ∧ n • Affine.Point.some x y hp = 0) :
    x.num.natAbs ≤ torsionBound m ∧ x.den ≤ torsionBound m := by
  let u := Direct.X m x
  have hu : u.num.natAbs ≤ Direct.limit m ∧ u.den ≤ Direct.limit m := by
    have h : height u.num u.den ≤ Direct.limit m := Direct.H_le ht
    rwa [height, Int.natAbs_natCast, max_le_iff] at h
  have he : u.num * (x.den : ℤ) =
      (((denominator m : ℤ)^2) * u.den) * x.num := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num]
    unfold u Direct.X
    ring
  obtain ⟨t,hn,hd⟩ := integral_factor (rat_coprime x) he
  have ht' : t ≠ 0 := by
    apply left_ne_zero_of_mul (b := (x.den : ℤ))
    rw [← hd]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (denominator_pos m).ne'))
      (by exact_mod_cast u.den_pos.ne')
  have hpos := Int.natAbs_pos.mpr ht'
  constructor
  · calc
      x.num.natAbs ≤ t.natAbs * x.num.natAbs := Nat.le_mul_of_pos_left _ hpos
      _ = u.num.natAbs := by rw [← Int.natAbs_mul, ← hn]
      _ ≤ Direct.limit m := hu.1
      _ ≤ torsionBound m := Nat.le_mul_of_pos_left _ (pow_pos (denominator_pos m) 2)
  · calc
      x.den ≤ t.natAbs * x.den := Nat.le_mul_of_pos_left _ hpos
      _ = denominator m ^ 2 * u.den := by
        have hd' := congrArg Int.natAbs hd.symm
        simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using hd'
      _ ≤ _ := Nat.mul_le_mul_left _ hu.2

def torsionCodes (m : Model) : List PCode :=
  let l := unique (Direct.candidates m)
  unique (rounds (m,l) l.length)

theorem prim_torsionCodes : Primrec torsionCodes :=
  let h := prim_unique.comp Direct.prim_candidates
  prim_unique.comp (prim_rounds.comp (Primrec.id.pair h) (Primrec.list_length.comp h))

theorem torsionCodes_sound (m : Model) : sound m (torsionCodes m) :=
  ((Direct.sound_candidates m).unique.rounds _).unique

theorem torsionCodes_nodup (m : Model) :
    ((torsionCodes m).map (readPoint m)).Nodup :=
  (unique_spec ((Direct.sound_candidates m).unique.rounds _)).1

theorem mem_torsionCodes_iff (m : Model) [(curve m).IsElliptic] (P : Points m) :
    (∃ c ∈ torsionCodes m, Represents m c P) ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0 := by
  let l := unique (Direct.candidates m)
  have hs : sound m l := (Direct.sound_candidates m).unique
  change covers m (unique (rounds (m,l) l.length)) P ↔ _
  rw [covers_unique (hs.rounds _)]
  constructor
  · exact survivors_torsion hs
  · rintro ⟨n,hn,hP⟩
    apply (covers_rounds hs l.length P).mpr
    intro i _
    apply (covers_unique (Direct.sound_candidates m) _).mpr
    apply Direct.candidates_cover
    refine ⟨n,hn,?_⟩
    rw [← mul_nsmul', mul_nsmul, hP, nsmul_zero]

def torsionCount (m : Model) : ℕ := (torsionCodes m).length

theorem prim_torsionCount : Primrec torsionCount :=
  Primrec.list_length.comp prim_torsionCodes

theorem torsionCount_eq (m : Model) [(curve m).IsElliptic] :
    torsionCount m = Nat.card {P : Points m // ∃ n : ℕ, 0 < n ∧ n • P = 0} := by
  classical
  let t := ((torsionCodes m).map (readPoint m)).toFinset
  have he : {P : Points m | ∃ n : ℕ, 0 < n ∧ n • P = 0} = (↑t : Set (Points m)) := by
    ext P
    change (∃ n : ℕ, 0 < n ∧ n • P = 0) ↔ P ∈ t
    rw [← mem_torsionCodes_iff]
    exact (covers_iff_mem (torsionCodes_sound m) P).trans List.mem_toFinset.symm
  change torsionCount m = Nat.card {P : Points m | ∃ n : ℕ, 0 < n ∧ n • P = 0}
  rw [Nat.card_coe_set_eq, he, Set.ncard_coe_finset]
  unfold t
  rw [List.toFinset_card_of_nodup (torsionCodes_nodup m), List.length_map]
  rfl

def isTorsionCode (m : Model) (p : PCode) : Bool :=
  (torsionCodes m).any (eqCode p)

theorem prim_isTorsionCode : Primrec₂ isTorsionCode :=
  Primrec₂.mk (prim_any (prim_torsionCodes.comp .fst)
    (Primrec₂.mk (prim_eqCode.comp (Primrec.snd.comp .fst) .snd)))

theorem isTorsionCode_iff {m : Model} [(curve m).IsElliptic] {p : PCode} {P : Points m}
    (hp : Represents m p P) :
    isTorsionCode m p = true ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0 := by
  rw [← mem_torsionCodes_iff, isTorsionCode, List.any_eq_true]
  constructor
  · rintro ⟨q,hq,he⟩
    have hr := torsionCodes_sound m q hq
    rw [(eqCode_iff hp hr).mp he]
    exact ⟨q,hq,hr⟩
  · rintro ⟨q,hq,hr⟩
    exact ⟨q,hq,(eqCode_iff hp hr).mpr rfl⟩

/-- Detect torsion outside the kernel of doubling. -/
def extraTorsion (m : Model) : Bool :=
  (torsionCodes m).any fun p => !eqCode (addCode m (p,p)) none

theorem prim_extraTorsion : Primrec extraTorsion :=
  prim_any prim_torsionCodes (Primrec₂.mk (Primrec.not.comp
    (prim_eqCode.comp (prim_addCode.comp .fst (Primrec.snd.pair .snd)) (.const none))))

theorem extraTorsion_iff (m : Model) [(curve m).IsElliptic] :
    extraTorsion m = true ↔
      ∃ P : Points m, (2 : ℕ) • P ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ n • P = 0 := by
  rw [extraTorsion, List.any_eq_true]
  constructor
  · rintro ⟨p,hp,he⟩
    have hr := torsionCodes_sound m p hp
    refine ⟨readPoint m p, ?_, (mem_torsionCodes_iff m _).mp ⟨p,hp,hr⟩⟩
    rw [two_nsmul, ne_eq, ← eqCode_iff (hr.add hr) Represents.zero]
    rw [Bool.not_eq_true'] at he
    exact Bool.eq_false_iff.mp he
  · rintro ⟨P,hP,ht⟩
    obtain ⟨p,hp,hr⟩ := (mem_torsionCodes_iff m P).mpr ht
    refine ⟨p,hp,?_⟩
    rw [two_nsmul, ne_eq, ← eqCode_iff (hr.add hr) Represents.zero] at hP
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr hP

end EffectiveBSD.RationalPoints
