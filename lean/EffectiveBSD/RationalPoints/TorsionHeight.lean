/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.IntegralModel
import EffectiveBSD.RationalPoints.FiberGeometry
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Sqrt
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Primitive coordinates and an effective height bound

The cofactor argument uses ordinary integer arithmetic in reduced
projective coordinates. Integer square roots give an efficient
upper bound for the cube root of the resulting coefficient sum.
-/

namespace EffectiveBSD.RationalPoints.Torsion

open GoodEuler ZCode

def cubic (a b c d x z : ℤ) : ℤ := a*x^3 + b*x^2*z + c*x*z^2 + d*z^3

def height (x z : ℤ) : ℕ := max x.natAbs z.natAbs

theorem integral_factor {r s f g : ℤ} (hq : IsCoprime r s) (he : f*s = g*r) :
    ∃ t : ℤ, f = t*r ∧ g = t*s := by
  obtain ⟨u,v,hu⟩ := hq
  refine ⟨u*f+v*g, ?_, ?_⟩
  · calc
      f = (u*r + v*s)*f := by rw [hu, one_mul]
      _ = u*f*r + v*(f*s) := by ring
      _ = (u*f + v*g)*r := by rw [he]; ring
  · calc
      g = (u*r + v*s)*g := by rw [hu, one_mul]
      _ = u*(g*r) + v*g*s := by ring
      _ = (u*f + v*g)*s := by rw [← he]; ring

theorem rat_coprime (t : ℚ) : IsCoprime t.num (t.den : ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  exact t.reduced

def magnitude (z : ZCode) : ℕ := (val z).natAbs

theorem prim_magnitude : Primrec magnitude := by
  refine (Primrec.nat_add.comp (Primrec.fst.comp prim_trim)
    (Primrec.snd.comp prim_trim)).of_eq ?_
  intro z
  unfold magnitude trim val
  dsimp
  omega

/-- Tighten an upper bound t for an unknown h with h³ ≤ n.
Then h⁴ ≤ nt, so floor fourth roots retain h. -/
def tighten (n t : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (n*t))

theorem prim_tighten : Primrec₂ tighten :=
  Primrec₂.mk (Primrec.nat_sqrt.comp (Primrec.nat_sqrt.comp (Primrec.nat_mul.comp .fst .snd)))

theorem le_tighten {h n t : ℕ} (hc : h^3 ≤ n) (ht : h ≤ t) :
    h ≤ tighten n t := by
  rw [tighten, Nat.le_sqrt', Nat.le_sqrt', ← pow_mul]
  rw [show 2*2 = 3+1 by decide, pow_succ]
  exact Nat.mul_le_mul hc ht

def cap (n : ℕ) : ℕ := tighten n (tighten n (tighten n (tighten n (tighten n n))))

theorem prim_cap : Primrec cap :=
  prim_tighten.comp .id (prim_tighten.comp .id (prim_tighten.comp .id
    (prim_tighten.comp .id (prim_tighten.comp .id .id))))

theorem le_cap {h n : ℕ} (hc : h^3 ≤ n) : h ≤ cap n := by
  have h₀ : h ≤ h^3 := by
    by_cases hz : h = 0
    · simp [hz]
    simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (show 1 ≤ 3 by decide)
  exact le_tighten hc (le_tighten hc (le_tighten hc (le_tighten hc
    (le_tighten hc (h₀.trans hc)))))

end EffectiveBSD.RationalPoints.Torsion
