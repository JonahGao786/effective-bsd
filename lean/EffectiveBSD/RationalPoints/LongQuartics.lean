/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.RationalPoints.TorsionHeight
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.LinearCombination

/-!
# Exact Bézout certificates for unscaled long models

These integral polynomial identities retain the original integral abscissa.
Absolute sums of the actual cubic coefficients replace a worst-case bound.
-/

namespace EffectiveBSD.RationalPoints.Torsion.Direct

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.atPair (p : Cubic) (x z : ℤ) : ℤ := cubic p.a p.b p.c p.d x z

def Cubic.mass (p : Cubic) : ℕ := p.a.natAbs + p.b.natAbs + p.c.natAbs + p.d.natAbs

theorem Cubic.estimate (p : Cubic) (x z : ℤ) :
    (p.atPair x z).natAbs ≤ p.mass * height x z ^ 3 := by
  have hx : x.natAbs ≤ height x z := le_max_left _ _
  have hz : z.natAbs ≤ height x z := le_max_right _ _
  unfold atPair cubic
  refine (Int.natAbs_add_le ..).trans ?_
  refine (Nat.add_le_add (Int.natAbs_add_le ..) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (Int.natAbs_add_le ..) le_rfl) le_rfl).trans ?_
  simp only [Int.natAbs_mul, Int.natAbs_pow]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left p.a.natAbs (Nat.pow_le_pow_left hx 3))
    (Nat.mul_le_mul (Nat.mul_le_mul_left p.b.natAbs (Nat.pow_le_pow_left hx 2)) hz))
    (Nat.mul_le_mul (Nat.mul_le_mul_left p.c.natAbs hx) (Nat.pow_le_pow_left hz 2)))
    (Nat.mul_le_mul_left p.d.natAbs (Nat.pow_le_pow_left hz 3))).trans_eq ?_
  unfold mass
  ring

variable (W : WeierstrassCurve ℤ)

def num (x z : ℤ) : ℤ := x^4 - W.b₄*x^2*z^2 - 2*W.b₆*x*z^3 - W.b₈*z^4
def den (x z : ℤ) : ℤ := 4*x^3*z + W.b₂*x^2*z^2 + 2*W.b₄*x*z^3 + W.b₆*z^4

def xleft : Cubic :=
  ⟨W.Δ,
    4*(W.b₂*W.b₄*W.b₈ - W.b₂*W.b₆^2 - W.b₆*W.b₈),
    -W.b₂*W.b₆*W.b₈ + 12*W.b₄^2*W.b₈ - 11*W.b₄*W.b₆^2,
    6*W.b₄*W.b₆*W.b₈ - 6*W.b₆^3⟩

def xright : Cubic :=
  ⟨-W.b₂*W.b₄*W.b₈ + W.b₂*W.b₆^2 + W.b₆*W.b₈,
    -W.b₂*W.b₆*W.b₈ + 5*W.b₄^2*W.b₈ - 4*W.b₄*W.b₆^2,
    -W.b₂*W.b₈^2 + 13*W.b₄*W.b₆*W.b₈ - 12*W.b₆^3,
    6*W.b₄*W.b₈^2 - 6*W.b₆^2*W.b₈⟩

def zleft : Cubic := ⟨0, -48, -8*W.b₂, W.b₂^2 - 32*W.b₄⟩

def zright : Cubic := ⟨12, -W.b₂, -10*W.b₄, W.b₂*W.b₄ - 27*W.b₆⟩

def cost : ℕ := max ((xleft W).mass + (xright W).mass)
  ((zleft W).mass + (zright W).mass)

theorem cast_b₈ :
    (W.b₈ : ℚ) = ((W.b₂ : ℚ) * W.b₆ - (W.b₄ : ℚ)^2) / 4 := by
  have h := congrArg (Int.cast : ℤ → ℚ) W.b_relation
  push_cast at h
  linear_combination (1/4 : ℚ) * h

set_option maxHeartbeats 1200000 in
theorem bezout_num (x z : ℤ) :
    (xleft W).atPair x z * num W x z + (xright W).atPair x z * den W x z = W.Δ*x^7 := by
  unfold Cubic.atPair xleft xright cubic num den WeierstrassCurve.Δ
  dsimp only
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [cast_b₈]
  ring

set_option maxHeartbeats 700000 in
theorem bezout_den (x z : ℤ) :
    (zleft W).atPair x z * num W x z + (zright W).atPair x z * den W x z = W.Δ*z^7 := by
  unfold Cubic.atPair zleft zright cubic num den WeierstrassCurve.Δ
  dsimp only
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [cast_b₈]
  ring

private theorem component {x z r s d t j : ℤ} {u v : Cubic}
    (hd : d ≠ 0) (ht : t ∣ d)
    (he : d*j^7 = t*(u.atPair x z * r + v.atPair x z * s)) :
    j.natAbs^7 ≤ height x z ^ 3 * ((u.mass + v.mass)*height r s) := by
  have hdl := Int.natAbs_pos.mpr hd
  have hr : r.natAbs ≤ height r s := le_max_left _ _
  have hs : s.natAbs ≤ height r s := le_max_right _ _
  have htd := Nat.le_of_dvd hdl (Int.natAbs_dvd_natAbs.mpr ht)
  apply Nat.le_of_mul_le_mul_left _ hdl
  rw [← Int.natAbs_pow, ← Int.natAbs_mul, he, Int.natAbs_mul]
  refine Nat.mul_le_mul htd ?_
  refine (Int.natAbs_add_le ..).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul]
  refine (Nat.add_le_add (Nat.mul_le_mul (u.estimate x z) hr)
    (Nat.mul_le_mul (v.estimate x z) hs)).trans_eq ?_
  ring

theorem direct_height {W : WeierstrassCurve ℤ} {x z r s : ℤ}
    (hd : W.Δ ≠ 0) (hp : IsCoprime x z) (hq : IsCoprime r s)
    (he : num W x z * s = den W x z * r) :
    height x z ^ 4 ≤ cost W * height r s := by
  obtain ⟨t,hf,hg⟩ := integral_factor hq he
  have hx : W.Δ * x^7 =
      t*((xleft W).atPair x z * r+(xright W).atPair x z * s) := by
    rw [← bezout_num, hf,hg]
    ring
  have hz : W.Δ * z^7 =
      t*((zleft W).atPair x z * r+(zright W).atPair x z * s) := by
    rw [← bezout_den, hf,hg]
    ring
  have ht : t ∣ W.Δ := by
    have hc : IsCoprime (x^7) (z^7) := hp.pow
    obtain ⟨i,j,hij⟩ := hc
    have h : W.Δ = i * (W.Δ * x^7) + j * (W.Δ * z^7) := by
      calc
        W.Δ = W.Δ * (i*x^7+j*z^7) := by rw [hij, mul_one]
        _ = _ := by ring
    rw [h,hx,hz]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  by_cases hzero : height x z = 0
  · simp [hzero]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.pos_of_ne_zero hzero) 3)
  rw [← pow_add]
  rcases le_total x.natAbs z.natAbs with hl | hl
  · have hm : height x z = z.natAbs := max_eq_right hl
    have h : (zleft W).mass + (zright W).mass ≤ cost W := le_max_right ..
    rw [hm]
    simpa only [hm] using (component hd ht hz).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
  · have hm : height x z = x.natAbs := max_eq_left hl
    have h : (xleft W).mass + (xright W).mass ≤ cost W := le_max_left ..
    rw [hm]
    simpa only [hm] using (component hd ht hx).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))

theorem cost_pos (W : WeierstrassCurve ℤ) : 0 < cost W := by
  have : 0 < (zleft W).mass + (zright W).mass := by
    unfold Cubic.mass zleft zright
    dsimp only
    omega
  exact this.trans_le (le_max_right ..)

end EffectiveBSD.RationalPoints.Torsion.Direct
