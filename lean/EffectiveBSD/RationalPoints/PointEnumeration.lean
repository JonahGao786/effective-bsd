/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A uniformly primitive-recursive surjective enumeration, with a proved
interpretation in Mathlib's actual group of nonsingular affine points.
-/
import EffectiveBSD.RationalPoints.CurveCode
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace EffectiveBSD.RationalPoints

open QCode Model WeierstrassCurve

abbrev XY := QCode × QCode
abbrev PCode := Option XY
abbrev Points (c : Model) := (curve c).toAffine.Point

def rhs (c : Model) (x : QCode) : QCode :=
  add (add (add (mul (mul x x) x) (mul (a₂ c) (mul x x))) (mul (a₄ c) x)) (a₆ c)

def lhs (c : Model) (p : XY) : QCode :=
  add (add (mul p.2 p.2) (mul (mul (a₁ c) p.1) p.2)) (mul (a₃ c) p.2)

def tangent (c : Model) (x : QCode) : QCode :=
  add (add (mul (lit 3) (mul x x)) (mul (mul (lit 2) (a₂ c)) x)) (a₄ c)

def negY (c : Model) (p : XY) : QCode :=
  sub (sub (neg p.2) (mul (a₁ c) p.1)) (a₃ c)

/-- The equation and a nonvanishing partial derivative. -/
def good (c : Model) (p : XY) : Bool :=
  eqb (lhs c p) (rhs c p.1) &&
    (!(eqb (mul (a₁ c) p.2) (tangent c p.1)) || !(eqb p.2 (negY c p)))

theorem prim_rhs : Primrec₂ rhs := by
  apply Primrec₂.mk
  have x : Primrec fun p : Model × QCode => p.2 := .snd
  exact prim_add.comp
    (prim_add.comp (prim_add.comp (prim_mul.comp (prim_mul.comp x x) x)
      (prim_mul.comp (prim_a₂.comp .fst) (prim_mul.comp x x)))
      (prim_mul.comp (prim_a₄.comp .fst) x))
    (prim_a₆.comp .fst)

theorem prim_lhs : Primrec₂ lhs := by
  apply Primrec₂.mk
  have x : Primrec fun p : Model × XY => p.2.1 := Primrec.fst.comp .snd
  have y : Primrec fun p : Model × XY => p.2.2 := Primrec.snd.comp .snd
  exact prim_add.comp
    (prim_add.comp (prim_mul.comp y y) (prim_mul.comp (prim_mul.comp (prim_a₁.comp .fst) x) y))
    (prim_mul.comp (prim_a₃.comp .fst) y)

theorem prim_tangent : Primrec₂ tangent := by
  apply Primrec₂.mk
  have x : Primrec fun p : Model × QCode => p.2 := .snd
  exact prim_add.comp (prim_add.comp (prim_mul.comp (.const _) (prim_mul.comp x x))
    (prim_mul.comp (prim_mul.comp (.const _) (prim_a₂.comp .fst)) x)) (prim_a₄.comp .fst)

theorem prim_negY : Primrec₂ negY :=
  Primrec₂.mk (prim_sub.comp (prim_sub.comp (prim_neg.comp (Primrec.snd.comp .snd))
    (prim_mul.comp (prim_a₁.comp .fst) (Primrec.fst.comp .snd))) (prim_a₃.comp .fst))

theorem prim_good : Primrec₂ good := by
  apply Primrec₂.mk
  have x : Primrec fun p : Model × XY => p.2.1 := Primrec.fst.comp .snd
  have y : Primrec fun p : Model × XY => p.2.2 := Primrec.snd.comp .snd
  exact Primrec.and.comp (prim_eqb.comp (prim_lhs.comp .fst .snd) (prim_rhs.comp .fst x))
    (Primrec.or.comp
      (Primrec.not.comp (prim_eqb.comp (prim_mul.comp (prim_a₁.comp .fst) y)
        (prim_tangent.comp .fst x)))
      (Primrec.not.comp (prim_eqb.comp y (prim_negY.comp .fst .snd))))

@[simp] theorem val_negY (c : Model) (p : XY) :
    val (negY c p) = (curve c).toAffine.negY (val p.1) (val p.2) := by
  simp [negY, Affine.negY, curve]

theorem good_iff (c : Model) (p : XY) :
    good c p = true ↔ (curve c).toAffine.Nonsingular (val p.1) (val p.2) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp [good, ← Bool.not_eq_true, lhs, rhs, tangent, negY, curve, pow_succ]

/-- Every input code yields a legitimate point. Off-curve and singular
affine inputs are assigned the identity. -/
def readPoint (c : Model) : PCode → Points c
  | none => 0
  | some p =>
    if h : good c p = true then
      .some _ _ ((good_iff c p).mp h)
    else 0

/-- Machine codes that actually represent a point. -/
inductive Represents (c : Model) : PCode → Points c → Prop
  | zero : Represents c none 0
  | affine (p : XY) (h : (curve c).toAffine.Nonsingular (val p.1) (val p.2)) :
      Represents c (some p) (.some _ _ h)

theorem Represents.read {c : Model} {p : PCode} {P : Points c}
    (h : Represents c p P) : readPoint c p = P := by
  cases h with
  | zero => rfl
  | affine p h => simp only [readPoint, dite_eq_left ((good_iff c p).mpr h)]

def normalize (c : Model) (p : PCode) : PCode :=
  p.bind fun q => bif good c q then some q else none

theorem prim_normalize : Primrec₂ normalize := by
  apply Primrec₂.mk
  exact Primrec.option_bind .snd (Primrec₂.mk (Primrec.cond
    (prim_good.comp (Primrec.fst.comp .fst) .snd) (Primrec.option_some.comp .snd) (.const none)))

theorem normalize_represents (c : Model) (p : PCode) :
    Represents c (normalize c p) (readPoint c p) := by
  cases p with
  | none => exact .zero
  | some p =>
    by_cases h : good c p = true
    · simp only [normalize, Option.bind_some, h, Bool.cond_true, readPoint, dite_eq_left]
      exact .affine p ((good_iff c p).mp h)
    · simp only [normalize, Option.bind_some, Bool.eq_false_iff.mpr h, Bool.cond_false,
        readPoint]
      exact .zero

def indexCode (i : ℕ) : PCode := (Encodable.decode i : Option PCode).getD none

theorem prim_indexCode : Primrec indexCode :=
  Primrec.option_getD.comp Primrec.decode (.const _)

@[simp] theorem indexCode_encode (p : PCode) :
    indexCode (Encodable.encode p) = p := by simp [indexCode]

def points (c : Model) (i : ℕ) : Points c := readPoint c (indexCode i)

def pointCode (c : Model) (i : ℕ) : PCode := normalize c (indexCode i)

theorem prim_pointCode : Primrec₂ pointCode :=
  Primrec₂.mk (prim_normalize.comp .fst (prim_indexCode.comp .snd))

theorem represents_points (c : Model) (i : ℕ) :
    Represents c (pointCode c i) (points c i) := normalize_represents _ _

theorem points_surjective (c : Model) : Function.Surjective (points c) := by
  intro P
  cases P with
  | zero =>
    refine ⟨Encodable.encode (none : PCode), ?_⟩
    rw [points, indexCode_encode]
    rfl
  | some x y h =>
    let p : XY := (ofRat x, ofRat y)
    have hxy : (curve c).toAffine.Nonsingular (val p.1) (val p.2) := by simpa [p] using h
    refine ⟨Encodable.encode (some p), ?_⟩
    rw [points, indexCode_encode, (Represents.affine p hxy).read]
    simp [p]

end EffectiveBSD.RationalPoints
