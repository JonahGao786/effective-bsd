/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.RationalPoints.LongQuartics

/-! Point heights in the integral long equation, including two-torsion. -/

namespace EffectiveBSD.RationalPoints.Torsion.Direct

open WeierstrassCurve GoodEuler

def W (m : Model) : WeierstrassCurve ℤ := integerCurve (integralize m)

def X (m : Model) (x : ℚ) : ℚ := (denominator m : ℚ)^2 * x

private theorem b₂_scale (m : Model) :
    ((W m).b₂ : ℚ) = (denominator m : ℚ)^2 * (curve m).b₂ := by
  have h := congrArg WeierstrassCurve.b₂ (integralize_eq m)
  simpa [W, WeierstrassCurve.variableChange_b₂, scalingChange] using h.symm

private theorem b₄_scale (m : Model) :
    ((W m).b₄ : ℚ) = (denominator m : ℚ)^4 * (curve m).b₄ := by
  have h := congrArg WeierstrassCurve.b₄ (integralize_eq m)
  simpa [W, WeierstrassCurve.variableChange_b₄, scalingChange] using h.symm

private theorem b₆_scale (m : Model) :
    ((W m).b₆ : ℚ) = (denominator m : ℚ)^6 * (curve m).b₆ := by
  have h := congrArg WeierstrassCurve.b₆ (integralize_eq m)
  simpa [W, WeierstrassCurve.variableChange_b₆, scalingChange] using h.symm

private theorem b₈_scale (m : Model) :
    ((W m).b₈ : ℚ) = (denominator m : ℚ)^8 * (curve m).b₈ := by
  have h := congrArg WeierstrassCurve.b₈ (integralize_eq m)
  simpa [W, WeierstrassCurve.variableChange_b₈, scalingChange] using h.symm

private def f (m : Model) (x : ℚ) : ℚ :=
  x^4 - (curve m).b₄*x^2 - 2*(curve m).b₆*x - (curve m).b₈

private def g (m : Model) (x : ℚ) : ℚ :=
  4*x^3 + (curve m).b₂*x^2 + 2*(curve m).b₄*x + (curve m).b₆

private theorem cast_num (m : Model) (x : ℚ) :
    (num (W m) (X m x).num (X m x).den : ℚ) =
      ((X m x).den : ℚ)^4 * (denominator m : ℚ)^8 * f m x := by
  unfold num f
  push_cast
  rw [← Rat.mul_den_eq_num, b₄_scale, b₆_scale, b₈_scale]
  unfold X
  ring

private theorem cast_den (m : Model) (x : ℚ) :
    (den (W m) (X m x).num (X m x).den : ℚ) =
      ((X m x).den : ℚ)^4 * (denominator m : ℚ)^6 * g m x := by
  unfold den g
  push_cast
  rw [← Rat.mul_den_eq_num, b₂_scale, b₄_scale, b₆_scale]
  unfold X
  ring

private theorem finite {m : Model} {x y u v : ℚ}
    {hp : (curve m).toAffine.Nonsingular x y}
    {hq : (curve m).toAffine.Nonsingular u v}
    (h : (2 : ℕ) • Affine.Point.some x y hp = Affine.Point.some u v hq) :
    f m x = u * g m x := by
  obtain ⟨q,rfl⟩ : ∃ q : QCode, QCode.val q = u := ⟨QCode.ofRat u, QCode.val_ofRat u⟩
  have he := half_abscissa (u := q) h
  simp only [Quartic.Holds, halfPoly, QCode.val_mul, QCode.val_add, QCode.val_lit,
    Model.val_b₂, Model.val_b₄, Model.val_b₆, Model.val_b₈] at he
  push_cast at he
  unfold f g
  rw [he]
  ring

private theorem at_infinity {m : Model} {x y : ℚ}
    {hp : (curve m).toAffine.Nonsingular x y}
    (h : (2 : ℕ) • Affine.Point.some x y hp = 0) : g m x = 0 := by
  have hy : y = (curve m).toAffine.negY x y := by
    by_contra hne
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne] at h
    exact Affine.Point.some_ne_zero _ h
  have he := hp.1
  rw [Affine.equation_iff] at he
  rw [Affine.negY] at hy
  rw [g, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination -4 * he + (2*y+(curve m).a₁*x+(curve m).a₃) * hy

def H {m : Model} : Points m → ℕ
  | .zero => 1
  | .some x _ _ => height (X m x).num (X m x).den

theorem H_pos {m : Model} (P : Points m) : 0 < H P := by
  cases P with
  | zero => exact Nat.one_pos
  | some x y hp =>
    rw [H, height, Int.natAbs_natCast]
    exact (X m x).den_pos.trans_le (le_max_right ..)

theorem H_double {m : Model} [(curve m).IsElliptic] (P : Points m) :
    H P ^ 4 ≤ cost (W m) * H ((2 : ℕ) • P) := by
  have hd : (W m).Δ ≠ 0 := integralize_delta_ne (m := m)
  cases P with
  | zero =>
    change 1^4 ≤ cost (W m) * H ((2 : ℕ) • (0 : Points m))
    rw [one_pow]
    exact Nat.mul_pos (cost_pos ..) (H_pos ..)
  | some x y hp =>
    generalize h : (2 : ℕ) • Affine.Point.some x y hp = Q
    cases Q with
    | zero =>
      have h0 : den (W m) (X m x).num (X m x).den = 0 := by
        apply Int.cast_injective (α := ℚ)
        rw [cast_den, at_infinity h, mul_zero, Int.cast_zero]
      have hinf : IsCoprime (1 : ℤ) 0 := ⟨1,0,by decide⟩
      exact direct_height hd (rat_coprime (X m x)) hinf (by simp [h0])
    | some u v hq =>
      refine direct_height hd (rat_coprime (X m x)) (rat_coprime (X m u)) ?_
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, Int.cast_mul, cast_num, cast_den, finite h, Int.cast_natCast,
        ← Rat.mul_den_eq_num]
      unfold X
      ring

theorem H_cube {m : Model} [(curve m).IsElliptic] {P : Points m}
    (ht : ∃ n : ℕ, 0 < n ∧ n • P = 0) : H P ^ 3 ≤ cost (W m) := by
  obtain ⟨n,hn,hP⟩ := ht
  obtain ⟨k,_,hk⟩ := (Finset.range n).exists_max_image (fun i => H (i • P))
    ⟨0, Finset.mem_range.mpr hn⟩
  have hm (i : ℕ) : H (i • P) ≤ H (k • P) := by
    rw [nsmul_eq_mod_nsmul i hP]
    exact hk _ (Finset.mem_range.mpr (Nat.mod_lt i hn))
  have h₁ := hm 1
  rw [one_nsmul] at h₁
  refine (Nat.pow_le_pow_left h₁ 3).trans ?_
  apply Nat.le_of_mul_le_mul_right _ (H_pos (k • P))
  rw [← pow_succ]
  refine (H_double (k • P)).trans (Nat.mul_le_mul_left _ ?_)
  rw [← mul_nsmul]
  exact hm _

end EffectiveBSD.RationalPoints.Torsion.Direct
