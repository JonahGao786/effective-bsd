/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A primitive-recursive implementation of the affine group law.
Each operation is proved correct for codes of actual Mathlib points.
-/
import EffectiveBSD.RationalPoints.PointEnumeration

namespace EffectiveBSD.RationalPoints

open QCode Model WeierstrassCurve

theorem represents_of_eq {c : Model} {x y : ℚ} (p : XY)
    (h : (curve c).toAffine.Nonsingular x y)
    (hx : val p.1 = x) (hy : val p.2 = y) :
    Represents c (some p) (.some x y h) := by
  subst x y
  exact .affine p h

def sameXY (p q : XY) : Bool := eqb p.1 q.1 && eqb p.2 q.2

def eqCode (p q : PCode) : Bool :=
  bif p.isSome then q.isSome && sameXY (p.getD default) (q.getD default) else !q.isSome

theorem prim_sameXY : Primrec₂ sameXY :=
  Primrec₂.mk (Primrec.and.comp
    (prim_eqb.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
    (prim_eqb.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd)))

theorem prim_eqCode : Primrec₂ eqCode :=
  Primrec₂.mk (Primrec.cond (Primrec.option_isSome.comp .fst)
    (Primrec.and.comp (Primrec.option_isSome.comp .snd)
      (prim_sameXY.comp (Primrec.option_getD_default.comp .fst)
        (Primrec.option_getD_default.comp .snd)))
    (Primrec.not.comp (Primrec.option_isSome.comp .snd)))

theorem eqCode_iff {c : Model} {p q : PCode} {P Q : Points c}
    (hp : Represents c p P) (hq : Represents c q Q) :
    eqCode p q = true ↔ P = Q := by
  cases hp <;> cases hq <;> simp [eqCode, sameXY, Affine.Point.zero_def]

def negCode (c : Model) (p : PCode) : PCode :=
  p.map fun v => (v.1, negY c v)

theorem prim_negCode : Primrec₂ negCode := by
  apply Primrec₂.mk
  have hp : Primrec₂ fun (a : Model × PCode) (v : XY) => (v.1, negY a.1 v) :=
    Primrec₂.mk ((Primrec.fst.comp .snd).pair (prim_negY.comp (Primrec.fst.comp .fst) .snd))
  exact Primrec.option_map (f := fun a : Model × PCode => a.2) .snd hp

theorem Represents.neg {c : Model} {p : PCode} {P : Points c}
    (hp : Represents c p P) : Represents c (negCode c p) (-P) := by
  cases hp with
  | zero => exact .zero
  | affine p h =>
    apply represents_of_eq (p.1, negY c p) ((Affine.nonsingular_neg ..).mpr h) rfl
    exact val_negY c p

def chord (c : Model) (r : XY × XY) : QCode :=
  bif eqb r.1.1 r.2.1 then
    bif eqb r.1.2 (negY c r.2) then lit 0
    else div (sub (tangent c r.1.1) (mul (a₁ c) r.1.2)) (sub r.1.2 (negY c r.1))
  else div (sub r.1.2 r.2.2) (sub r.1.1 r.2.1)

def sumX (c : Model) (r : XY × XY) : QCode :=
  let s := chord c r
  sub (sub (sub (add (mul s s) (mul (a₁ c) s)) (a₂ c)) r.1.1) r.2.1

def sumY (c : Model) (r : XY × XY) : QCode :=
  let x := sumX c r
  negY c (x, add (mul (chord c r) (sub x r.1.1)) r.1.2)

def joinXY (c : Model) (r : XY × XY) : PCode :=
  bif eqb r.1.1 r.2.1 && eqb r.1.2 (negY c r.2) then none
  else some (sumX c r, sumY c r)

def addCode (c : Model) (r : PCode × PCode) : PCode :=
  bif r.1.isSome then
    bif r.2.isSome then joinXY c (r.1.getD default, r.2.getD default) else r.1
  else r.2

theorem prim_chord : Primrec₂ chord := by
  apply Primrec₂.mk
  have p : Primrec fun z : Model × XY × XY => z.2.1 := Primrec.fst.comp .snd
  have q : Primrec fun z : Model × XY × XY => z.2.2 := Primrec.snd.comp .snd
  have x := Primrec.fst.comp p
  have y := Primrec.snd.comp p
  have u := Primrec.fst.comp q
  have v := Primrec.snd.comp q
  exact Primrec.cond (prim_eqb.comp x u)
    (Primrec.cond (prim_eqb.comp y (prim_negY.comp .fst q)) (.const _)
      (prim_div.comp (prim_sub.comp (prim_tangent.comp .fst x)
        (prim_mul.comp (prim_a₁.comp .fst) y)) (prim_sub.comp y (prim_negY.comp .fst p))))
    (prim_div.comp (prim_sub.comp y v) (prim_sub.comp x u))

theorem prim_sumX : Primrec₂ sumX := by
  apply Primrec₂.mk
  have s : Primrec fun z : Model × XY × XY => chord z.1 z.2 := prim_chord.comp .fst .snd
  exact prim_sub.comp (prim_sub.comp (prim_sub.comp
    (prim_add.comp (prim_mul.comp s s) (prim_mul.comp (prim_a₁.comp .fst) s)) (prim_a₂.comp .fst))
    (Primrec.fst.comp (Primrec.fst.comp .snd))) (Primrec.fst.comp (Primrec.snd.comp .snd))

theorem prim_sumY : Primrec₂ sumY := by
  apply Primrec₂.mk
  have x : Primrec fun z : Model × XY × XY => sumX z.1 z.2 := prim_sumX.comp .fst .snd
  have p : Primrec fun z : Model × XY × XY => z.2.1 := Primrec.fst.comp .snd
  exact prim_negY.comp .fst (x.pair (prim_add.comp
    (prim_mul.comp (prim_chord.comp .fst .snd) (prim_sub.comp x (Primrec.fst.comp p)))
    (Primrec.snd.comp p)))

theorem prim_joinXY : Primrec₂ joinXY := by
  apply Primrec₂.mk
  have p : Primrec fun z : Model × XY × XY => z.2.1 := Primrec.fst.comp .snd
  have q : Primrec fun z : Model × XY × XY => z.2.2 := Primrec.snd.comp .snd
  exact Primrec.cond (Primrec.and.comp
    (prim_eqb.comp (Primrec.fst.comp p) (Primrec.fst.comp q))
    (prim_eqb.comp (Primrec.snd.comp p) (prim_negY.comp .fst q))) (.const _)
    (Primrec.option_some.comp ((prim_sumX.comp .fst .snd).pair (prim_sumY.comp .fst .snd)))

theorem prim_addCode : Primrec₂ addCode := by
  apply Primrec₂.mk
  have p : Primrec fun z : Model × PCode × PCode => z.2.1 := Primrec.fst.comp .snd
  have q : Primrec fun z : Model × PCode × PCode => z.2.2 := Primrec.snd.comp .snd
  exact Primrec.cond (Primrec.option_isSome.comp p) (Primrec.cond (Primrec.option_isSome.comp q)
    (prim_joinXY.comp .fst ((Primrec.option_getD_default.comp p).pair
      (Primrec.option_getD_default.comp q))) p) q

@[simp] theorem val_chord (c : Model) (r : XY × XY) :
    val (chord c r) = (curve c).toAffine.slope
      (val r.1.1) (val r.2.1) (val r.1.2) (val r.2.2) := by
  simp only [chord, Bool.cond_eq_ite, eqb_iff, val_negY, Affine.slope]
  split_ifs <;> simp [tangent, curve, pow_two]

@[simp] theorem val_sumX (c : Model) (r : XY × XY) :
    val (sumX c r) = (curve c).toAffine.addX (val r.1.1) (val r.2.1)
      ((curve c).toAffine.slope (val r.1.1) (val r.2.1) (val r.1.2) (val r.2.2)) := by
  simp [sumX, curve, pow_two]

@[simp] theorem val_sumY (c : Model) (r : XY × XY) :
    val (sumY c r) = (curve c).toAffine.addY (val r.1.1) (val r.2.1) (val r.1.2)
      ((curve c).toAffine.slope (val r.1.1) (val r.2.1) (val r.1.2) (val r.2.2)) := by
  simp [sumY, Affine.addY, Affine.negAddY]

theorem Represents.add {c : Model} {p q : PCode} {P Q : Points c}
    (hp : Represents c p P) (hq : Represents c q Q) :
    Represents c (addCode c (p, q)) (P + Q) := by
  cases hp with
  | zero =>
    rw [zero_add]
    exact hq
  | affine p hp =>
    cases hq with
    | zero =>
      rw [add_zero]
      exact .affine p hp
    | affine q hq =>
      change Represents c (joinXY c (p, q)) _
      simp only [joinXY, Bool.cond_eq_ite, Bool.and_eq_true_iff, eqb_iff, val_negY]
      split
      · next h =>
          rw [Affine.Point.add_of_Y_eq h.1 h.2]
          exact .zero
      · next h =>
          rw [Affine.Point.add_some h]
          exact represents_of_eq _ (Affine.nonsingular_add hp hq h)
            (val_sumX c (p, q)) (val_sumY c (p, q))

def diffCode (c : Model) (ij : ℕ × ℕ) : PCode :=
  addCode c (pointCode c ij.1, negCode c (pointCode c ij.2))

theorem prim_diffCode : Primrec₂ diffCode :=
  Primrec₂.mk (prim_addCode.comp .fst
    ((prim_pointCode.comp .fst (Primrec.fst.comp .snd)).pair
      (prim_negCode.comp .fst (prim_pointCode.comp .fst (Primrec.snd.comp .snd)))))

theorem represents_diff (c : Model) (i j : ℕ) :
    Represents c (diffCode c (i, j)) (points c i - points c j) := by
  rw [sub_eq_add_neg]
  exact (represents_points c i).add (represents_points c j).neg

end EffectiveBSD.RationalPoints
