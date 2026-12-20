/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Natural-number input codes for arbitrary rational Weierstrass equations.
Validity and the repair of singular inputs are primitive recursive.
-/
import EffectiveBSD.RationalPoints.RationalCode
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

namespace EffectiveBSD.RationalPoints

open QCode

abbrev Model := QCode × QCode × QCode × QCode × QCode

namespace Model

def a₁ (c : Model) : QCode := c.1
def a₂ (c : Model) : QCode := c.2.1
def a₃ (c : Model) : QCode := c.2.2.1
def a₄ (c : Model) : QCode := c.2.2.2.1
def a₆ (c : Model) : QCode := c.2.2.2.2

theorem prim_a₁ : Primrec a₁ := .fst
theorem prim_a₂ : Primrec a₂ := Primrec.fst.comp .snd
theorem prim_a₃ : Primrec a₃ := Primrec.fst.comp (Primrec.snd.comp .snd)
theorem prim_a₄ : Primrec a₄ := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
theorem prim_a₆ : Primrec a₆ := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))

end Model

open Model

def curve (c : Model) : WeierstrassCurve ℚ :=
  ⟨val (a₁ c), val (a₂ c), val (a₃ c), val (a₄ c), val (a₆ c)⟩

def ofCurve (E : WeierstrassCurve ℚ) : Model :=
  (ofRat E.a₁, ofRat E.a₂, ofRat E.a₃, ofRat E.a₄, ofRat E.a₆)

@[simp] theorem curve_ofCurve (E : WeierstrassCurve ℚ) : curve (ofCurve E) = E := by
  simp [curve, ofCurve, a₁, a₂, a₃, a₄, a₆]

theorem curve_surjective : Function.Surjective curve := fun E => ⟨_, curve_ofCurve E⟩

def short (a b : QCode) : Model := (lit 0, lit 0, lit 0, a, b)

theorem prim_short : Primrec₂ short :=
  Primrec₂.mk ((Primrec.const _).pair ((Primrec.const _).pair
    ((Primrec.const _).pair (Primrec.fst.pair .snd))))

namespace Model

def b₂ (c : Model) : QCode := add (mul (a₁ c) (a₁ c)) (mul (lit 4) (a₂ c))

def b₄ (c : Model) : QCode := add (mul (lit 2) (a₄ c)) (mul (a₁ c) (a₃ c))

def b₆ (c : Model) : QCode := add (mul (a₃ c) (a₃ c)) (mul (lit 4) (a₆ c))

def b₈ (c : Model) : QCode :=
  sub (add
    (sub (add (mul (mul (a₁ c) (a₁ c)) (a₆ c)) (mul (mul (lit 4) (a₂ c)) (a₆ c)))
      (mul (mul (a₁ c) (a₃ c)) (a₄ c)))
    (mul (a₂ c) (mul (a₃ c) (a₃ c)))) (mul (a₄ c) (a₄ c))

def delta (c : Model) : QCode :=
  add (sub (sub (mul (neg (mul (b₂ c) (b₂ c))) (b₈ c))
        (mul (lit 8) (mul (mul (b₄ c) (b₄ c)) (b₄ c))))
      (mul (lit 27) (mul (b₆ c) (b₆ c))))
    (mul (mul (mul (lit 9) (b₂ c)) (b₄ c)) (b₆ c))

@[simp] theorem val_b₂ (c : Model) : val (b₂ c) = (curve c).b₂ := by
  simp [b₂, WeierstrassCurve.b₂, curve, pow_two]

@[simp] theorem val_b₄ (c : Model) : val (b₄ c) = (curve c).b₄ := by
  simp [b₄, WeierstrassCurve.b₄, curve]

@[simp] theorem val_b₆ (c : Model) : val (b₆ c) = (curve c).b₆ := by
  simp [b₆, WeierstrassCurve.b₆, curve, pow_two]

@[simp] theorem val_b₈ (c : Model) : val (b₈ c) = (curve c).b₈ := by
  simp [b₈, WeierstrassCurve.b₈, curve, pow_two]

@[simp] theorem val_delta (c : Model) : val (delta c) = (curve c).Δ := by
  simp [delta, WeierstrassCurve.Δ, pow_succ]

theorem prim_b₂ : Primrec b₂ :=
  prim_add.comp (prim_mul.comp prim_a₁ prim_a₁) (prim_mul.comp (.const _) prim_a₂)

theorem prim_b₄ : Primrec b₄ :=
  prim_add.comp (prim_mul.comp (.const _) prim_a₄) (prim_mul.comp prim_a₁ prim_a₃)

theorem prim_b₆ : Primrec b₆ :=
  prim_add.comp (prim_mul.comp prim_a₃ prim_a₃) (prim_mul.comp (.const _) prim_a₆)

theorem prim_b₈ : Primrec b₈ :=
  prim_sub.comp (prim_add.comp
    (prim_sub.comp (prim_add.comp
      (prim_mul.comp (prim_mul.comp prim_a₁ prim_a₁) prim_a₆)
      (prim_mul.comp (prim_mul.comp (.const _) prim_a₂) prim_a₆))
      (prim_mul.comp (prim_mul.comp prim_a₁ prim_a₃) prim_a₄))
    (prim_mul.comp prim_a₂ (prim_mul.comp prim_a₃ prim_a₃)))
    (prim_mul.comp prim_a₄ prim_a₄)

theorem prim_delta : Primrec delta :=
  prim_add.comp (prim_sub.comp (prim_sub.comp
    (prim_mul.comp (prim_neg.comp (prim_mul.comp prim_b₂ prim_b₂)) prim_b₈)
    (prim_mul.comp (.const _) (prim_mul.comp (prim_mul.comp prim_b₄ prim_b₄) prim_b₄)))
    (prim_mul.comp (.const _) (prim_mul.comp prim_b₆ prim_b₆)))
    (prim_mul.comp (prim_mul.comp (prim_mul.comp (.const _) prim_b₂) prim_b₄) prim_b₆)

end Model

def valid (c : Model) : Bool := !(eqb (delta c) (lit 0))

theorem prim_valid : Primrec valid :=
  Primrec.not.comp (prim_eqb.comp prim_delta (.const _))

theorem valid_iff (c : Model) : valid c = true ↔ (curve c).IsElliptic := by
  have h : valid c = true ↔ (curve c).Δ ≠ 0 := by
    simp [valid, ← Bool.not_eq_true]
  rw [h]
  constructor
  · intro hd
    exact ⟨isUnit_iff_ne_zero.mpr hd⟩
  · intro hE
    exact isUnit_iff_ne_zero.mp (curve c).isUnit_Δ

def standard : Model := short (neg (lit 1)) (lit 0)

theorem valid_standard : valid standard = true := by decide

/-- A total coding of elliptic equations, changing only singular inputs. -/
def repair (c : Model) : Model := bif valid c then c else standard

theorem prim_repair : Primrec repair := Primrec.cond prim_valid .id (.const _)

theorem repair_of_valid {c : Model} (hc : (curve c).IsElliptic) : repair c = c := by
  simp [repair, (valid_iff c).mpr hc]

theorem repair_isElliptic (c : Model) : (curve (repair c)).IsElliptic := by
  apply (valid_iff _).mp
  cases h : valid c <;> simp [repair, h, valid_standard]

theorem repaired_surjective (E : WeierstrassCurve ℚ) [hE : E.IsElliptic] :
    ∃ c : Model, curve (repair c) = E := by
  refine ⟨ofCurve E, ?_⟩
  rw [repair_of_valid (by simpa only [curve_ofCurve] using hE), curve_ofCurve]

end EffectiveBSD.RationalPoints
