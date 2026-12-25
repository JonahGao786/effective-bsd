/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Rational angles in positive integer coordinates a=r-s, b=r+s.
The cosine is (b-a)/(a+b) and the area is n√(ab).
-/
import EffectiveBSD.Triangles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace EffectiveBSD.Angles

def cosine (a b : ℕ) : ℚ := ((b : ℚ)-a) / ((a : ℚ)+b)

structure Triangle (a b n : ℕ) (u v w : ℚ) : Prop where
  hu : 0 < u
  hv : 0 < v
  hw : 0 < w
  product : u*v = ((a:ℚ)+b)*n
  law : w^2 = u^2 + v^2 - 2*((b:ℚ)-a)*n

def Congruent (a b n : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < n ∧ ∃ u v w, Triangle a b n u v w

variable {a b n : ℕ} {u v w : ℚ}

theorem cosine_bounds (ha : 0 < a) (hb : 0 < b) :
    -1 < cosine a b ∧ cosine a b < 1 := by
  have hp : 0 < (a : ℚ)+b := by positivity
  unfold cosine
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith [show 0 < (a : ℚ) by positivity, show 0 < (b : ℚ) by positivity]

theorem Triangle.cosine_eq (h : Triangle a b n u v w) (ha : 0 < a) (hb : 0 < b) :
    (u^2 + v^2 - w^2)/(2*u*v) = cosine a b := by
  have := h.hu
  have := h.hv
  rw [cosine, div_eq_div_iff (by positivity) (by positivity), mul_assoc 2 u v,
    h.product, h.law]
  ring

/-- The cosine formula also verifies the square of the intended area. -/
theorem Triangle.area_sq (h : Triangle a b n u v w) (ha : 0 < a) (hb : 0 < b) :
    (u*v)^2 * (1 - cosine a b ^ 2) / 4 = (n : ℚ)^2 * a * b := by
  have hp : (a : ℚ)+b ≠ 0 := by positivity
  rw [h.product, cosine]
  field_simp
  ring

theorem Triangle.strict (h : Triangle a b n u v w) (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) : u < v+w ∧ v < u+w ∧ w < u+v := by
  have hl : (u-v)^2 < w^2 := by
    rw [h.law]
    nlinarith [h.product, show 0 < (a:ℚ)*n by positivity]
  have hr : w^2 < (u+v)^2 := by
    rw [h.law]
    nlinarith [h.product, show 0 < (b:ℚ)*n by positivity]
  have he := sq_lt_sq.mp hl
  rw [abs_of_pos h.hw, abs_lt] at he
  have he' := sq_lt_sq.mp hr
  rw [abs_of_pos h.hw, abs_of_pos (add_pos h.hu h.hv)] at he'
  exact ⟨by linarith, by linarith, he'⟩

theorem congruent_mul_sq (a b n : ℕ) {k : ℕ} (hk : 0 < k) :
    Congruent a b (n*k^2) ↔ Congruent a b n := by
  have hc : 0 < (k : ℚ) := by positivity
  constructor
  · rintro ⟨ha,hb,hn,u,v,w,h⟩
    refine ⟨ha,hb,Nat.pos_of_mul_pos_right hn,u/k,v/k,w/k,
      div_pos h.hu hc, div_pos h.hv hc, div_pos h.hw hc,?_,?_⟩
    · rw [div_mul_div_comm, h.product, Nat.cast_mul, Nat.cast_pow]
      field_simp
    · rw [div_pow, div_pow, div_pow, h.law, Nat.cast_mul, Nat.cast_pow]
      field_simp
  · rintro ⟨ha,hb,hn,u,v,w,h⟩
    refine ⟨ha,hb,by positivity,u*k,v*k,w*k,
      mul_pos h.hu hc, mul_pos h.hv hc, mul_pos h.hw hc,?_,?_⟩
    · rw [mul_mul_mul_comm u _ v, h.product, Nat.cast_mul, Nat.cast_pow]
      ring
    · rw [mul_pow, mul_pow, mul_pow, h.law, Nat.cast_mul, Nat.cast_pow]
      ring

theorem congruent_squarefree (a b n : ℕ) :
    Congruent a b n ↔ Congruent a b (squarefreePart n) := by
  have h := congruent_mul_sq a b (squarefreePart n) (squareScale_pos n)
  rwa [squarefreePart_mul_sq] at h

theorem right_angle (n : ℕ) : Congruent 1 1 n ↔ CongruentNumber n := by
  constructor
  · rintro ⟨_,_,_,u,v,w,h⟩
    refine ⟨u,v,w,h.hu,h.hv,h.hw,?_,?_⟩
    · simpa using h.law.symm
    · simpa [one_add_one_eq_two] using h.product
  · rintro ⟨u,v,w,hu,hv,hw,hl,hp⟩
    have hn : 0 < n := by
      by_contra! h
      have e : n = 0 := by omega
      simp [e, (mul_pos hu hv).ne'] at hp
    refine ⟨by decide,by decide,hn,u,v,w,hu,hv,hw,?_,?_⟩
    · simpa [one_add_one_eq_two] using hp
    · simpa using hl.symm

end EffectiveBSD.Angles
