/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
The associated full-two-torsion curve, with both maps between triangles
and rational points outside the subgroup killed by two.
-/
import EffectiveBSD.Angles.Geometry
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.GroupTheory.OrderOfElement

open WeierstrassCurve

namespace EffectiveBSD.Angles

abbrev E (a b n : ℕ) : WeierstrassCurve ℚ :=
  ⟨0, ((b:ℚ)-a)*n, 0, -(a:ℚ)*b*n^2, 0⟩

variable {a b n : ℕ} {x y : ℚ}

theorem discriminant (a b n : ℕ) :
    (E a b n).Δ = 16*(a:ℚ)^2*b^2*((a:ℚ)+b)^2*n^6 := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem elliptic (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) : (E a b n).IsElliptic := by
  constructor
  rw [discriminant, isUnit_iff_ne_zero]
  positivity

theorem equation_iff :
    (E a b n).toAffine.Equation x y ↔
      y^2 = x*(x-(a:ℚ)*n)*(x+(b:ℚ)*n) := by
  rw [Affine.equation_iff]
  dsimp only [E]
  constructor <;> intro h <;> linear_combination h

theorem nonsingular_of_ne (h : y^2 = x*(x-(a:ℚ)*n)*(x+(b:ℚ)*n)) (hy : y ≠ 0) :
    (E a b n).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨equation_iff.mpr h, Or.inr ?_⟩
  dsimp only [E]
  intro he
  exact hy (by linear_combination he / 2)

theorem twice_ne_iff (hp : (E a b n).toAffine.Nonsingular x y) :
    (2:ℕ) • (Affine.Point.some x y hp) ≠ 0 ↔ y ≠ 0 := by
  rw [two_nsmul]
  constructor
  · intro h hy
    exact h (Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, hy]))
  · intro hy
    have hneg : y ≠ (E a b n).toAffine.negY x y := by
      simp only [Affine.negY]
      intro he
      exact hy (by linear_combination he / 2)
    rw [Affine.Point.add_self_of_Y_ne hneg]
    exact Affine.Point.some_ne_zero _

/-- Extract a point without choosing a square root in the ground field. -/
theorem of_triangle {u v w : ℚ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (h : Triangle a b n u v w) :
    ∃ P : (E a b n).toAffine.Point, (2:ℕ) • P ≠ 0 := by
  let x : ℚ := (u^2 - ((b:ℚ)-a)*n + u*w)/2
  have hrel : (u*w)^2 = (u^2-((b:ℚ)-a)*n)^2 + 4*a*b*n^2 := by
    rw [mul_pow, h.law]
    have hh := congrArg (fun r : ℚ => r^2) h.product
    linear_combination hh
  have he : x^2 - (u^2-((b:ℚ)-a)*n)*x = (a:ℚ)*b*n^2 := by
    unfold x
    linear_combination hrel / 4
  have hx : x ≠ 0 := by
    intro hx
    rw [hx, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, sub_zero] at he
    exact (show 0 < (a:ℚ)*b*n^2 by positivity).ne he
  have hy := mul_ne_zero h.hu.ne' hx
  have hf : (u*x)^2 = x*(x-(a:ℚ)*n)*(x+(b:ℚ)*n) := by
    linear_combination -x * he
  have hp := nonsingular_of_ne hf hy
  exact ⟨_, (twice_ne_iff hp).mpr hy⟩

/-- The absolute values produce positive lengths even on the other real component. -/
theorem to_triangle (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hp : (E a b n).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ u v w, Triangle a b n u v w := by
  let u := (x-(a:ℚ)*n)*(x+(b:ℚ)*n)/y
  let v := ((a:ℚ)+b)*n*x/y
  let w := (x^2+(a:ℚ)*b*n^2)/y
  have he := equation_iff.mp hp.1
  have huv : u*v = ((a:ℚ)+b)*n := by
    unfold u v
    rw [div_mul_div_comm, ← sq y, div_eq_iff (pow_ne_zero _ hy), he]
    ring
  have hpos : 0 < u*v := by rw [huv]; positivity
  have hw : w ≠ 0 := div_ne_zero (by positivity) hy
  refine ⟨|u|,|v|,|w|,abs_pos.mpr (left_ne_zero_of_mul hpos.ne'),
    abs_pos.mpr (right_ne_zero_of_mul hpos.ne'),abs_pos.mpr hw,?_,?_⟩
  · rw [← abs_mul, abs_of_pos hpos, huv]
  rw [sq_abs, sq_abs, sq_abs]
  unfold u v w
  rw [div_pow, div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ hy),
    sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hy), he]
  ring

theorem congruent_iff_point (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) :
    Congruent a b n ↔ ∃ P : (E a b n).toAffine.Point, (2:ℕ) • P ≠ 0 := by
  constructor
  · rintro ⟨_,_,_,u,v,w,h⟩
    exact of_triangle ha hb hn h
  · rintro ⟨P,hP⟩
    match P,hP with
    | .zero,hP => exact (hP (by rw [two_nsmul]; rfl)).elim
    | .some x y hp,hP =>
      exact ⟨ha,hb,hn,to_triangle ha hb hn hp ((twice_ne_iff hp).mp hP)⟩

def Extra (W : WeierstrassCurve ℚ) : Prop :=
  ∃ P : W.toAffine.Point, (2:ℕ) • P ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ m • P = 0

theorem point_iff_rank_or_extra (W : WeierstrassCurve ℚ) :
    (∃ P : W.toAffine.Point, (2:ℕ) • P ≠ 0) ↔
      Module.rank ℤ W.toAffine.Point ≠ 0 ∨ Extra W := by
  have hr : Module.rank ℤ W.toAffine.Point ≠ 0 ↔
      ∃ P : W.toAffine.Point, ¬ IsOfFinAddOrder P := by
    rw [Ne, rank_eq_zero_iff, not_forall]
    exact exists_congr fun P => not_congr isOfFinAddOrder_iff_zsmul_eq_zero.symm
  rw [hr]
  constructor
  · rintro ⟨P,hP⟩
    by_cases h : IsOfFinAddOrder P
    · exact .inr ⟨P,hP,isOfFinAddOrder_iff_nsmul_eq_zero.mp h⟩
    · exact .inl ⟨P,h⟩
  · rintro (⟨P,hP⟩ | ⟨P,hP,_⟩)
    · exact ⟨P,fun h => hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,h⟩)⟩
    · exact ⟨P,hP⟩

theorem congruent_iff_rank_or_extra (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) :
    Congruent a b n ↔
      Module.rank ℤ (E a b n).toAffine.Point ≠ 0 ∨ Extra (E a b n) :=
  (congruent_iff_point ha hb hn).trans (point_iff_rank_or_extra _)

end EffectiveBSD.Angles
