/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.SignedCode
import EffectiveBSD.RationalPoints.CurveCode
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Data.Nat.Cast.Field

/-! Integer coefficients and effective denominator clearing for arbitrary long models. -/

namespace EffectiveBSD.GoodEuler

open ZCode

abbrev ZModel := ZCode × ZCode × ZCode × ZCode × ZCode

namespace ZModel

def a₁ (c : ZModel) : ZCode := c.1
def a₂ (c : ZModel) : ZCode := c.2.1
def a₃ (c : ZModel) : ZCode := c.2.2.1
def a₄ (c : ZModel) : ZCode := c.2.2.2.1
def a₆ (c : ZModel) : ZCode := c.2.2.2.2

theorem prim_a₁ : Primrec a₁ := .fst
theorem prim_a₂ : Primrec a₂ := Primrec.fst.comp .snd
theorem prim_a₃ : Primrec a₃ := Primrec.fst.comp (Primrec.snd.comp .snd)
theorem prim_a₄ : Primrec a₄ := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
theorem prim_a₆ : Primrec a₆ := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))

end ZModel

open ZModel

def integerCurve (c : ZModel) : WeierstrassCurve ℤ :=
  ⟨val (a₁ c), val (a₂ c), val (a₃ c), val (a₄ c), val (a₆ c)⟩

namespace ZModel

def b₂ (c : ZModel) : ZCode := add (mul (a₁ c) (a₁ c)) (mul (lit 4) (a₂ c))

def b₄ (c : ZModel) : ZCode := add (mul (lit 2) (a₄ c)) (mul (a₁ c) (a₃ c))

def b₆ (c : ZModel) : ZCode := add (mul (a₃ c) (a₃ c)) (mul (lit 4) (a₆ c))

def b₈ (c : ZModel) : ZCode :=
  sub (add
    (sub (add (mul (mul (a₁ c) (a₁ c)) (a₆ c)) (mul (mul (lit 4) (a₂ c)) (a₆ c)))
      (mul (mul (a₁ c) (a₃ c)) (a₄ c)))
    (mul (a₂ c) (mul (a₃ c) (a₃ c)))) (mul (a₄ c) (a₄ c))

def delta (c : ZModel) : ZCode :=
  add (sub (sub (mul (neg (mul (b₂ c) (b₂ c))) (b₈ c))
        (mul (lit 8) (mul (mul (b₄ c) (b₄ c)) (b₄ c))))
      (mul (lit 27) (mul (b₆ c) (b₆ c))))
    (mul (mul (mul (lit 9) (b₂ c)) (b₄ c)) (b₆ c))

@[simp] theorem val_b₂ (c : ZModel) : val (b₂ c) = (integerCurve c).b₂ := by
  simp [b₂, WeierstrassCurve.b₂, integerCurve, pow_two]

@[simp] theorem val_b₄ (c : ZModel) : val (b₄ c) = (integerCurve c).b₄ := by
  simp [b₄, WeierstrassCurve.b₄, integerCurve]

@[simp] theorem val_b₆ (c : ZModel) : val (b₆ c) = (integerCurve c).b₆ := by
  simp [b₆, WeierstrassCurve.b₆, integerCurve, pow_two]

@[simp] theorem val_b₈ (c : ZModel) : val (b₈ c) = (integerCurve c).b₈ := by
  simp [b₈, WeierstrassCurve.b₈, integerCurve, pow_two]

@[simp] theorem val_delta (c : ZModel) : val (delta c) = (integerCurve c).Δ := by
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

end ZModel

def excluded (c : ZModel) (p : ℕ) : Bool := divides p (delta c)

theorem prim_excluded : Primrec₂ excluded :=
  Primrec₂.mk (prim_divides.comp .snd (prim_delta.comp .fst))

theorem excluded_iff (c : ZModel) (p : ℕ) :
    excluded c p = true ↔ (p : ℤ) ∣ (integerCurve c).Δ := by
  rw [excluded, divides_iff, val_delta]

open RationalPoints

def denominator (m : Model) :=
  QCode.den (Model.a₁ m) * QCode.den (Model.a₂ m) * QCode.den (Model.a₃ m) *
    QCode.den (Model.a₄ m) * QCode.den (Model.a₆ m)

theorem denominator_pos (m : Model) : 0 < denominator m :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (QCode.den_pos _) (QCode.den_pos _)) (QCode.den_pos _)) (QCode.den_pos _))
    (QCode.den_pos _)

theorem prim_denominator : Primrec denominator :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (QCode.prim_den.comp Model.prim_a₁)
      (QCode.prim_den.comp Model.prim_a₂)) (QCode.prim_den.comp Model.prim_a₃))
    (QCode.prim_den.comp Model.prim_a₄)) (QCode.prim_den.comp Model.prim_a₆)

def scale (k d : ℕ) (q : QCode) : ZCode :=
  mul (lit (d^k / QCode.den q)) (q.1, q.2.1)

theorem prim_scale (k : ℕ) : Primrec₂ (scale k) :=
  Primrec₂.mk (prim_mul.comp
    (prim_lit.comp (Primrec.nat_div.comp (prim_nat_pow.comp .fst (.const k))
      (QCode.prim_den.comp .snd)))
    ((Primrec.fst.comp .snd).pair (Primrec.fst.comp (Primrec.snd.comp .snd))))

theorem val_scale {q : QCode} {k d : ℕ} (hk : k ≠ 0) (hd : QCode.den q ∣ d) :
    (val (scale k d q) : ℚ) = (d : ℚ)^k * QCode.val q := by
  have hv : QCode.den q ∣ d^k := hd.trans (dvd_pow_self d hk)
  rw [scale, val_mul, val_lit, Int.cast_mul, Int.cast_natCast, Nat.cast_div_charZero hv,
    Nat.cast_pow]
  simp only [val, QCode.val, Int.cast_sub, Int.cast_natCast]
  ring

/-- An integral equation in the rational isomorphism class of the input.
The weights of the long coefficients are 1, 2, 3, 4 and 6. -/
def integralize (m : Model) : ZModel :=
  let d := denominator m
  (scale 1 d (Model.a₁ m), scale 2 d (Model.a₂ m), scale 3 d (Model.a₃ m),
    scale 4 d (Model.a₄ m), scale 6 d (Model.a₆ m))

theorem prim_integralize : Primrec integralize :=
  ((prim_scale 1).comp prim_denominator Model.prim_a₁).pair
    (((prim_scale 2).comp prim_denominator Model.prim_a₂).pair
      (((prim_scale 3).comp prim_denominator Model.prim_a₃).pair
        (((prim_scale 4).comp prim_denominator Model.prim_a₄).pair
          ((prim_scale 6).comp prim_denominator Model.prim_a₆))))

def scalingChange (m : Model) : WeierstrassCurve.VariableChange ℚ :=
  ⟨(Units.mk0 (denominator m : ℚ)
    (by exact_mod_cast (denominator_pos m).ne'))⁻¹, 0, 0, 0⟩

theorem integralize_eq (m : Model) :
    scalingChange m • curve m = (integerCurve (integralize m)).map (Int.castRingHom ℚ) := by
  have h₁ : QCode.den (Model.a₁ m) ∣ denominator m :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have h₂ : QCode.den (Model.a₂ m) ∣ denominator m :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have h₃ : QCode.den (Model.a₃ m) ∣ denominator m :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have h₄ : QCode.den (Model.a₄ m) ∣ denominator m :=
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h₆ : QCode.den (Model.a₆ m) ∣ denominator m := dvd_mul_left _ _
  ext <;> simp [WeierstrassCurve.variableChange_def, scalingChange, curve, integerCurve,
    integralize, a₁, a₂, a₃, a₄, a₆,
    val_scale (k := 1) (by decide) h₁, val_scale (k := 2) (by decide) h₂,
    val_scale (k := 3) (by decide) h₃, val_scale (k := 4) (by decide) h₄,
    val_scale (k := 6) (by decide) h₆]

theorem integralize_delta_ne {m : Model} [h : (curve m).IsElliptic] :
    (integerCurve (integralize m)).Δ ≠ 0 := by
  intro he
  exact (scalingChange m • curve m).isUnit_Δ.ne_zero (by
    rw [integralize_eq, WeierstrassCurve.map_Δ, he, map_zero])

end EffectiveBSD.GoodEuler
