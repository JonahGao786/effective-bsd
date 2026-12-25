/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.RationalPoints.SquareDenominator
import EffectiveBSD.RationalPoints.DirectCost
import EffectiveBSD.RationalPoints.PointPruning

/-! A reduced search using only square denominators in the unshifted height box. -/

namespace EffectiveBSD.RationalPoints.Torsion.Direct

open WeierstrassCurve GoodEuler QCode

def unscale (m : Model) (u : QCode) : QCode :=
  div u (lit (denominator m ^ 2))

theorem prim_unscale : Primrec₂ unscale :=
  Primrec₂.mk (prim_div.comp .snd
    ((prim_nat_pow.comp (prim_denominator.comp .fst) (.const 2)).pair (.const (0,0))))

theorem unscale_eq {m : Model} {x : ℚ} {u : QCode} (h : val u = X m x) :
    val (unscale m u) = x := by
  rw [unscale, val_div, h, X, val_lit, Nat.cast_pow]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by exact_mod_cast (denominator_pos m).ne'))

def affineList (m : Model) (p : XY) : List PCode :=
  bif good m p then [some p] else []

theorem prim_affineList : Primrec₂ affineList :=
  Primrec₂.mk (Primrec.cond (prim_good.comp .fst .snd)
    (Primrec.list_cons.comp (Primrec.option_some.comp .snd) (.const [])) (.const []))

theorem sound_affineList (m : Model) (p : XY) : sound m (affineList m p) := by
  intro q hq
  cases h : good m p with
  | false => simp [affineList,h] at hq
  | true =>
    have he := (good_iff m p).mp h
    have hq' : q = some p := by simpa [affineList,h] using hq
    rw [hq', (Represents.affine p he).read]
    exact .affine p he

theorem affineList_covers {m : Model} {x y : ℚ} (p : XY)
    (hp : (curve m).toAffine.Nonsingular x y) (hx : val p.1 = x) (hy : val p.2 = y) :
    covers m (affineList m p) (.some x y hp) := by
  have h : good m p = true := (good_iff m p).mpr (by rw [hx,hy]; exact hp)
  exact ⟨some p, by simp [affineList,h], represents_of_eq p hp hx hy⟩

def above (m : Model) (u : QCode) : List PCode :=
  let x := unscale m u
  affineList m (x, upperY m x) ++ affineList m (x, lowerY m x)

theorem prim_above : Primrec₂ above := by
  apply Primrec₂.mk
  have hx : Primrec (fun z : Model × QCode => unscale z.1 z.2) := prim_unscale.comp .fst .snd
  exact Primrec.list_append.comp
    (prim_affineList.comp .fst (hx.pair (prim_upperY.comp .fst hx)))
    (prim_affineList.comp .fst (hx.pair (prim_lowerY.comp .fst hx)))

theorem sound_above (m : Model) (u : QCode) : sound m (above m u) := by
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · exact sound_affineList m _ p h
  · exact sound_affineList m _ p h

theorem above_covers {m : Model} {x y : ℚ} (hp : (curve m).toAffine.Nonsingular x y)
    {u : QCode} (hu : val u = X m x) :
    covers m (above m u) (.some x y hp) := by
  have hx := unscale_eq hu
  have he : (curve m).toAffine.Equation (val (unscale m u)) y := by rw [hx]; exact hp.1
  rcases ordinate_cases he with hy|hy
  · obtain ⟨p,hp',hr⟩ := affineList_covers (unscale m u, upperY m (unscale m u)) hp hx hy
    exact ⟨p,List.mem_append.mpr (Or.inl hp'),hr⟩
  · obtain ⟨p,hp',hr⟩ := affineList_covers (unscale m u, lowerY m (unscale m u)) hp hx hy
    exact ⟨p,List.mem_append.mpr (Or.inr hp'),hr⟩

def row (m : Model) (j : ℕ) : List PCode :=
  (List.range (2*limit m+1)).flatMap fun i => above m (frac i (limit m) ((j+1)^2))

theorem prim_row : Primrec₂ row := by
  apply Primrec₂.mk
  have h : Primrec₂ (fun (z : Model × ℕ) (i : ℕ) => above z.1 (frac i (limit z.1) ((z.2+1)^2))) :=
    Primrec₂.mk (prim_above.comp (Primrec.fst.comp .fst) (prim_frac .snd
      (prim_limit.comp (Primrec.fst.comp .fst))
      (prim_nat_pow.comp (Primrec.succ.comp (Primrec.snd.comp .fst)) (.const 2))))
  exact Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.nat_mul.comp (.const _) (prim_limit.comp .fst)))) h

def candidates (m : Model) : List PCode :=
  none :: (List.range (Nat.sqrt (limit m))).flatMap (row m)

theorem prim_candidates : Primrec candidates :=
  Primrec.list_cons.comp (.const none)
    (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_sqrt.comp prim_limit)) prim_row)

theorem sound_candidates (m : Model) : sound m (candidates m) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · exact .zero
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hj
  exact sound_above m _ p hi

theorem signed_box {u : ℚ} {L : ℕ} (h : height u.num u.den ≤ L)
    (hs : ∃ t : ℕ, u.den = t^2) :
    ∃ j < Nat.sqrt L, ∃ i < 2*L+1, val (frac i L ((j+1)^2)) = u := by
  rw [height, Int.natAbs_natCast, max_le_iff] at h
  obtain ⟨t,ht⟩ := hs
  have hpos : 0 < t := Nat.pos_of_ne_zero (by intro e; simp [e] at ht)
  have hle : t ≤ Nat.sqrt L := Nat.le_sqrt'.mpr (ht ▸ h.2)
  let i := (u.num + L).toNat
  have hi : (i : ℤ) - L = u.num := by unfold i; omega
  have hq : (i : ℚ) - L = u.num := by exact_mod_cast hi
  refine ⟨t-1,by omega,i,by omega,?_⟩
  rw [Nat.sub_add_cancel hpos, ← ht, val_frac _ _ _ u.den_pos, hq, Rat.num_div_den]

theorem candidates_cover {m : Model} [(curve m).IsElliptic] {P : Points m}
    (ht : ∃ n : ℕ, 0 < n ∧ n • P = 0) : covers m (candidates m) P := by
  cases P with
  | zero => exact ⟨none,List.mem_cons_self,.zero⟩
  | some x y hp =>
    obtain ⟨j,hj,i,hi,hu⟩ := signed_box (u := X m x) (H_le ht) (square_X hp.1)
    obtain ⟨p,hp',hr⟩ := above_covers hp hu
    exact ⟨p,List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨j,List.mem_range.mpr hj,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hp'⟩⟩)),hr⟩

end EffectiveBSD.RationalPoints.Torsion.Direct
