/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Two-adic dynamics for the four Im–Shin rational cosines.
The only exceptional valuation is 2 in the (2,8) or (8,2) case.
It maps to 3 and then to a negative valuation.
-/
import EffectiveBSD.Torsion

namespace EffectiveBSD.Angles

open CongruentTorsion
local notation "V" => padicValRat 2

def Four (a b : ℕ) : Prop :=
  (a = 2 ∧ b = 8) ∨ (a = 8 ∧ b = 2) ∨ (a = 1 ∧ b = 9) ∨ (a = 9 ∧ b = 1)

def regular (a b : ℕ) (t : ℚ) : Prop :=
  t ≠ 0 ∧ t - a ≠ 0 ∧ t + b ≠ 0

def dup (a b : ℕ) (t : ℚ) : ℚ :=
  (t^2+(a:ℚ)*b)^2 / (4*t*(t-a)*(t+b))

variable {a b : ℕ} {x y : ℚ}

theorem Four.positive (h : Four a b) : 0 < a ∧ 0 < b := by unfold Four at h; omega

theorem Four.profile (h : Four a b) :
    ∃ c : ℚ, c ≠ 0 ∧ (a:ℚ)*b = c^2 ∧
      ((V a = 0 ∧ V b = 0 ∧ V c = 0) ∨
       (V a = 1 ∧ V b = 3 ∧ V c = 2) ∨
       (V a = 3 ∧ V b = 1 ∧ V c = 2)) := by
  have h3 : V 3 = 0 := by
    simpa using v_int_of_odd (z := 3) (by decide)
  have h9 : V 9 = 0 := by
    simpa using v_int_of_odd (z := 9) (by decide)
  have h8 : V 8 = 3 := by
    rw [show (8:ℚ) = 2^3 by norm_num, padicValRat.pow, v_two]
    norm_num
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨4,by norm_num,by norm_num,.inr (.inl ⟨v_two,h8,v_four⟩)⟩
  · exact ⟨4,by norm_num,by norm_num,.inr (.inr ⟨h8,v_two,v_four⟩)⟩
  · exact ⟨3,by norm_num,by norm_num,.inl ⟨by simp,h9,h3⟩⟩
  · exact ⟨3,by norm_num,by norm_num,.inl ⟨h9,by simp,h3⟩⟩

theorem v_sub_eqval (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x-y ≠ 0) (he : V x = V y) :
    V x + 1 ≤ V (x-y) := by
  have hv : V (x/y) = 0 := by rw [padicValRat.div hx hy, he, sub_self]
  have ht := one_le_v_sub_one (div_ne_zero hx hy)
    (fun h => hxy (sub_eq_zero.mpr ((div_eq_one_iff_eq hy).mp h))) hv
  rw [div_sub_one hy, padicValRat.div hxy hy] at ht
  omega

theorem v_sum_sq (hx : x ≠ 0) (hy : y ≠ 0) :
    V (x^2+y^2) = if V x = V y then 2 * V x + 1 else min (2 * V x) (2 * V y) := by
  have hp : x^2+y^2 ≠ 0 := by positivity
  split
  next he =>
    by_cases h : x-y = 0
    · rw [sub_eq_zero.mp h, ← two_mul, padicValRat.mul (by norm_num) (pow_ne_zero 2 hy),
        v_two, v_sq]
      ring
    have hh := v_sub_eqval hx hy h he
    have hm : 2*x*y ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hx) hy
    have ht : V (2*x*y) = 1 + V x + V y := by
      rw [padicValRat.mul (mul_ne_zero (by norm_num) hx) hy,
        padicValRat.mul (by norm_num) hx, v_two]
    rw [show x^2+y^2 = 2*x*y+(x-y)^2 by ring] at hp ⊢
    rw [padicValRat.add_eq_of_lt hp hm (pow_ne_zero 2 h)
      (by rw [ht,v_sq]; omega), ht]
    omega
  next he =>
    rw [padicValRat.add_eq_min hp (pow_ne_zero 2 hx) (pow_ne_zero 2 hy)
      (by rw [v_sq,v_sq]; omega), v_sq,v_sq]

theorem v_dup (h : Four a b) (hx : regular a b x) :
    V (dup a b x) = 2*V (x^2+(a:ℚ)*b) - 2 - V x - V (x-a) - V (x+b) := by
  obtain ⟨ha,hb⟩ := h.positive
  have ht : x^2+(a:ℚ)*b ≠ 0 := by positivity
  obtain ⟨h0,h1,h2⟩ := hx
  have hu : 4*x ≠ 0 := mul_ne_zero (by norm_num) h0
  rw [dup, padicValRat.div (pow_ne_zero 2 ht) (mul_ne_zero (mul_ne_zero hu h1) h2),
    v_sq, padicValRat.mul (mul_ne_zero hu h1) h2, padicValRat.mul hu h1,
    padicValRat.mul (by norm_num) h0, v_four]
  ring

theorem v_dup_neg (h : Four a b) (hx : regular a b x) (hv : V x < 0) :
    V (dup a b x) = V x - 2 := by
  have ha : 0 ≤ V (a:ℚ) := by rw [padicValRat.of_nat]; positivity
  have hb : 0 ≤ V (b:ℚ) := by rw [padicValRat.of_nat]; positivity
  obtain ⟨ha',hb'⟩ := h.positive
  have hm : (a:ℚ)*b ≠ 0 := by positivity
  have ht : x^2+(a:ℚ)*b ≠ 0 := by positivity
  rw [v_dup h hx]
  obtain ⟨h0,h1,h2⟩ := hx
  rw [sub_eq_add_neg x (a:ℚ)] at h1 ⊢
  rw [padicValRat.add_eq_of_lt ht (pow_ne_zero 2 h0) hm
      (by rw [v_sq, padicValRat.mul (by positivity) (by positivity)]; omega), v_sq,
    padicValRat.add_eq_of_lt h1 h0 (by exact neg_ne_zero.mpr (by positivity))
      (by rw [padicValRat.neg]; omega),
    padicValRat.add_eq_of_lt h2 h0 (by positivity) (by omega)]
  ring

theorem v_dup_cases (h : Four a b) (hx : regular a b x) :
    V (dup a b x) < 0 ∨ (V x = 2 ∧ V (dup a b x) = 3) := by
  obtain ⟨ha,hb⟩ := h.positive
  have ha' : (a:ℚ) ≠ 0 := by positivity
  have hb' : (b:ℚ) ≠ 0 := by positivity
  obtain ⟨c,hc,hab,hp⟩ := h.profile
  have he := v_dup h hx
  obtain ⟨h0,h1,h2⟩ := hx
  rw [hab, v_sum_sq h0 hc] at he
  have hu : V x = V a → V x + 1 ≤ V (x-a) := v_sub_eqval h0 ha' h1
  rw [sub_eq_add_neg x (a:ℚ)] at h1 he hu
  have hl := padicValRat.min_le_padicValRat_add (p := 2) h1
  have hr := padicValRat.min_le_padicValRat_add (p := 2) h2
  have hL := padicValRat.add_eq_min (p := 2) h1 h0 (neg_ne_zero.mpr ha')
  have hR := padicValRat.add_eq_min (p := 2) h2 h0 hb'
  rw [padicValRat.neg] at hl hL
  rcases hp with hp | hp | hp <;> split at he <;> omega

end EffectiveBSD.Angles
