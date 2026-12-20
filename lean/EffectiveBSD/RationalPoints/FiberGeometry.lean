/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Doubling fibers on long Weierstrass equations. If the target is finite,
the abscissa of any half satisfies a monic quartic. Completing the square
leaves at most two ordinate candidates at each abscissa.
-/
import EffectiveBSD.RationalPoints.PointEnumeration
import EffectiveBSD.RationalPoints.Quartic
import EffectiveBSD.RationalPoints.RationalRoot

namespace EffectiveBSD.RationalPoints

open QCode Model WeierstrassCurve

/-- The equation x⁴ = 4u x³ + (b₄ + b₂u)x² + (2b₆ + 2b₄u)x + b₈ + b₆u. -/
def halfPoly (c : Model) (u : QCode) : Quartic :=
  (mul (lit 4) u, add (b₄ c) (mul (b₂ c) u),
    add (mul (lit 2) (b₆ c)) (mul (mul (lit 2) (b₄ c)) u),
    add (b₈ c) (mul (b₆ c) u))

theorem prim_halfPoly : Primrec₂ halfPoly := by
  apply Primrec₂.mk
  exact (prim_mul.comp (.const _) .snd).pair
    ((prim_add.comp (prim_b₄.comp .fst) (prim_mul.comp (prim_b₂.comp .fst) .snd)).pair
      ((prim_add.comp (prim_mul.comp (.const _) (prim_b₆.comp .fst))
        (prim_mul.comp (prim_mul.comp (.const _) (prim_b₄.comp .fst)) .snd)).pair
        (prim_add.comp (prim_b₈.comp .fst) (prim_mul.comp (prim_b₆.comp .fst) .snd))))

set_option maxHeartbeats 1000000 in
private theorem duplication_identity {W : WeierstrassCurve ℚ} {x y u : ℚ}
    (he : W.toAffine.Equation x y) (hy : y ≠ W.toAffine.negY x y)
    (hu : W.toAffine.addX x x (W.toAffine.slope x x y y) = u) :
    x^4 = 4*u*x^3 + (W.b₄ + W.b₂*u)*x^2 + (2*W.b₆ + 2*W.b₄*u)*x + (W.b₈ + W.b₆*u) := by
  let d := y - W.toAffine.negY x y
  let m := 3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y
  let s := W.toAffine.slope x x y y
  have hs : s*d = m := by
    unfold s d m
    rw [Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
  have h : m^2 + W.a₁*m*d - (W.a₂ + 2*x + u)*d^2 = 0 := by
    rw [← hs]
    change s^2 + W.a₁*s - W.a₂ - x - x = u at hu
    linear_combination d^2 * hu
  rw [Affine.equation_iff] at he
  unfold d m Affine.negY at h
  rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination h + (W.a₁^2 + 4*W.a₂ + 8*x + 4*u) * he

theorem half_abscissa {c : Model} {x y v : ℚ} {u : QCode}
    {hp : (curve c).toAffine.Nonsingular x y}
    {ht : (curve c).toAffine.Nonsingular (val u) v}
    (h : (2 : ℕ) • (Affine.Point.some x y hp) = Affine.Point.some (val u) v ht) :
    Quartic.Holds (halfPoly c u) x := by
  rw [two_nsmul] at h
  have hy : y ≠ (curve c).toAffine.negY x y := by
    intro heq
    rw [Affine.Point.add_self_of_Y_eq heq] at h
    exact Affine.Point.some_ne_zero ht h.symm
  rw [Affine.Point.add_self_of_Y_ne hy] at h
  have hu := (Affine.Point.some.inj h).1
  simpa [Quartic.Holds, halfPoly] using
    (duplication_identity (W := curve c) hp.1 hy hu)

def linearY (c : Model) (x : QCode) : QCode := add (mul (a₁ c) x) (a₃ c)

def radicand (c : Model) (x : QCode) : QCode :=
  add (mul (linearY c x) (linearY c x)) (mul (lit 4) (rhs c x))

def upperY (c : Model) (x : QCode) : QCode :=
  div (sub (root (radicand c x)) (linearY c x)) (lit 2)

def lowerY (c : Model) (x : QCode) : QCode :=
  negY c (x, upperY c x)

theorem prim_linearY : Primrec₂ linearY :=
  Primrec₂.mk (prim_add.comp (prim_mul.comp (prim_a₁.comp .fst) .snd) (prim_a₃.comp .fst))

theorem prim_radicand : Primrec₂ radicand :=
  Primrec₂.mk (prim_add.comp
    (prim_mul.comp (prim_linearY.comp .fst .snd) (prim_linearY.comp .fst .snd))
    (prim_mul.comp (.const _) (prim_rhs.comp .fst .snd)))

theorem prim_upperY : Primrec₂ upperY :=
  Primrec₂.mk (prim_div.comp (prim_sub.comp (prim_root.comp (prim_radicand.comp .fst .snd))
    (prim_linearY.comp .fst .snd)) (.const _))

theorem prim_lowerY : Primrec₂ lowerY :=
  Primrec₂.mk (prim_negY.comp .fst (Primrec.snd.pair (prim_upperY.comp .fst .snd)))

theorem ordinate_cases {c : Model} {x : QCode} {y : ℚ}
    (he : (curve c).toAffine.Equation (val x) y) :
    val (upperY c x) = y ∨ val (lowerY c x) = y := by
  have hs : val (radicand c x) =
      (2*y + val (linearY c x)) * (2*y + val (linearY c x)) := by
    rw [Affine.equation_iff] at he
    simp [radicand, rhs, linearY]
    change y^2 + val (a₁ c)*val x*y + val (a₃ c)*y =
      val x^3 + val (a₂ c)*val x^2 + val (a₄ c)*val x + val (a₆ c) at he
    linear_combination -4 * he
  rcases root_cases hs with h|h
  · left
    simp [upperY, h]
  · right
    simp [lowerY, upperY, h, Affine.negY, curve, linearY]
    ring

end EffectiveBSD.RationalPoints
