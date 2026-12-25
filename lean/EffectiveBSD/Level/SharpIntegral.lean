/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Elementary divisibility at a common prime of c₄ and the discriminant

The raw equation gives extra divisibility at 2 and 3 without minimality.
At all primes, the c₄-c₆ relation gives divisibility of 1728 Δ by p².
-/

namespace EffectiveBSD.Level

open WeierstrassCurve

variable (W : WeierstrassCurve ℤ)

theorem deep_two (hc : (2 : ℤ) ∣ W.c₄) (hd : (2 : ℤ) ∣ W.Δ) :
    (16 : ℤ) ∣ W.Δ := by
  let V := W.map (Int.castRingHom (ZMod 2))
  have hc' : V.c₄ = 0 := by
    unfold V
    rw [map_c₄]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
  have hd' : V.Δ = 0 := by
    unfold V
    rw [map_Δ]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have h₁ : V.a₁ = 0 := eq_zero_of_pow_eq_zero (V.c₄_of_char_two.symm.trans hc')
  have h₃ : V.a₃ ^ 4 = 0 := by simpa [V.Δ_of_char_two, h₁] using hd'
  obtain ⟨a,ha⟩ : (2:ℤ) ∣ W.a₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁
  obtain ⟨b,hb⟩ : (2:ℤ) ∣ W.a₃ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero h₃)
  obtain ⟨c,hc₂⟩ : (4:ℤ) ∣ W.b₂ := ⟨a^2 + W.a₂, by rw [b₂,ha]; ring⟩
  obtain ⟨d,hc₄⟩ : (2:ℤ) ∣ W.b₄ := ⟨W.a₄ + 2*a*b, by rw [b₄,ha,hb]; ring⟩
  obtain ⟨e,hc₆⟩ : (4:ℤ) ∣ W.b₆ := ⟨b^2 + W.a₆, by rw [b₆,hb]; ring⟩
  refine ⟨-c^2*W.b₈ - 4*d^3 - 27*e^2 + 18*c*d*e, ?_⟩
  rw [Δ,hc₂,hc₄,hc₆]
  ring

theorem deep_three (hc : (3 : ℤ) ∣ W.c₄) (hd : (3 : ℤ) ∣ W.Δ) :
    (27 : ℤ) ∣ W.Δ := by
  let V := W.map (Int.castRingHom (ZMod 3))
  have hc' : V.c₄ = 0 := by
    unfold V
    rw [map_c₄]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
  have hd' : V.Δ = 0 := by
    unfold V
    rw [map_Δ]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have h₂ : V.b₂ = 0 := eq_zero_of_pow_eq_zero (V.c₄_of_char_three.symm.trans hc')
  have h₄ : V.b₄ = 0 := by
    rw [V.Δ_of_char_three, h₂, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_mul,
      zero_sub, ← neg_mul, show (-8 : ZMod 3) = 1 by decide, one_mul] at hd'
    exact eq_zero_of_pow_eq_zero hd'
  have h₈ : V.b₈ = 0 := by rw [V.b_relation_of_char_three, h₂,h₄]; simp
  dsimp only [V] at h₂ h₄ h₈
  rw [map_b₂] at h₂
  rw [map_b₄] at h₄
  rw [map_b₈] at h₈
  obtain ⟨a,ha⟩ : (3:ℤ) ∣ W.b₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₂
  obtain ⟨b,hb⟩ : (3:ℤ) ∣ W.b₄ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₄
  obtain ⟨c,hc₈⟩ : (3:ℤ) ∣ W.b₈ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₈
  refine ⟨-a^2*c - 8*b^3 - W.b₆^2 + 3*a*b*W.b₆, ?_⟩
  rw [Δ,ha,hb,hc₈]
  ring

theorem deep_prime {p : ℕ} (hp : p.Prime) (hc : (p : ℤ) ∣ W.c₄)
    (hd : (p : ℤ) ∣ W.Δ) : (p : ℤ)^2 ∣ 1728 * W.Δ := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hc' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
  have hd' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have he : ((W.c₆ : ZMod p))^2 = 0 := by
    have h := congrArg (Int.castRingHom (ZMod p)) W.c_relation
    simpa [hc',hd',eq_comm] using h
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ : (p : ℤ) ∣ W.c₆ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero he)
  refine ⟨(p:ℤ)*a^3 - b^2, ?_⟩
  rw [W.c_relation,ha,hb]
  ring

end EffectiveBSD.Level
