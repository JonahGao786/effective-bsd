/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import OAI.NumberTheory.RankCircuits.XL.Classic.Stages
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lower unipotent translates at a cubically divisible level

The key matrix calculation exchanges a translation by b/m with a lower
unipotent of parameter m²d. The left correction is integral and its lower
left entry is b m³ d². The same calculation applies to each summand of
the prime Hecke operator.
-/

noncomputable section

namespace EffectiveBSD.Level

open CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.RankCircuits.XL.Classic
open scoped MatrixGroups ModularForm

open Matrix

def low (t : ℤ) : SL(2, ℤ) := ⟨!![1, 0; t, 1], by simp⟩

def lower (t : ℤ) : G := qsl (low t)

theorem val_lower (t : ℤ) : (lower t).val = !![(1 : ℚ), 0; t, 1] := by
  rw [lower, val_qsl]
  simp [low]

theorem det_lower (t : ℤ) : (lower t).det.val = 1 := qsl_det _

theorem pos_lower (t : ℤ) : 0 < (lower t).det.val := by rw [det_lower]; exact one_pos

theorem lower_zero : lower 0 = 1 := by
  apply Units.ext
  rw [val_lower, Units.val_one, one_fin_two, Int.cast_zero]

theorem lower_add (u v : ℤ) : lower (u + v) = lower u * lower v := by
  apply Units.ext
  rw [val_lower, Units.val_mul, val_lower, val_lower, mul_fin_two]
  simp

def move (T : ℕ) (f : ℍ → ℂ) (x : ℕ) : ℍ → ℂ :=
  f ∣[(2 : ℤ)] lower ((T : ℤ) * x)

variable {N T m : ℕ} {f : ℍ → ℂ}

@[simp] theorem move_zero (T : ℕ) (f : ℍ → ℂ) : move T f 0 = f := by
  rw [move, Nat.cast_zero, mul_zero, lower_zero, SlashAction.slash_one]

theorem move_add (T : ℕ) (f : ℍ → ℂ) (x y : ℕ) :
    move T f (x+y) = move T (move T f x) y := by
  rw [move, Nat.cast_add, mul_add, lower_add, SlashAction.slash_mul]
  rfl

theorem move_congr (hf : InvAt 2 (Gamma0 N) f) (hT : N = T*m) {x y : ℕ}
    (hxy : (x : ZMod m) = y) : move T f x = move T f y := by
  have hd : (m : ℤ) ∣ (x : ℤ) - y :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [hxy, sub_self])
  have hl : low ((T : ℤ) * (x-y : ℤ)) ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    change (((T : ℤ) * (x-y : ℤ) : ℤ) : ZMod N) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    rw [hT, Nat.cast_mul]
    exact mul_dvd_mul_left _ hd
  have hact : f ∣[(2 : ℤ)] lower ((T : ℤ) * (x-y : ℤ)) = f := hf.qsl_slash _ hl
  rw [move, show (T : ℤ) * x = T * (x-y : ℤ) + (T : ℤ) * y by ring,
    lower_add, SlashAction.slash_mul, hact]
  rfl

theorem move_inv (hf : InvAt 2 (Gamma0 N) f) (hd : N ∣ T^2) (x : ℕ) :
    InvAt 2 (Gamma1 N) (move T f x) := by
  have hT : (T : ZMod N)^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hd
  unfold move
  apply hf.slash
  intro γ hγ
  let t := (T : ℤ)*x
  let δ := low t * γ * (low t)⁻¹
  refine ⟨δ, Gamma0_mem.mpr ?_, ?_⟩
  · obtain ⟨ha, hd', hc⟩ := (Gamma1_mem ..).mp hγ
    have he : (low t)⁻¹ = low (-t) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      apply Subtype.ext
      change !![(1 : ℤ), 0; -t, 1] * !![1, 0; t, 1] = (1 : Matrix (Fin 2) (Fin 2) ℤ)
      simp [one_fin_two]
    rw [show δ = low t * γ * (low t)⁻¹ from rfl, he]
    change (((!![1, 0; t, 1] * γ.val * !![1, 0; -t, 1]) 1 0 : ℤ) : ZMod N) = 0
    simp only [mul_apply, Fin.sum_univ_two]
    simp [t, ha, hd', hc]
    linear_combination -(x : ZMod N)^2 * γ 0 1 * hT
  · rw [show δ = low t * γ * (low t)⁻¹ from rfl, map_mul, map_mul, map_inv]
    exact (inv_mul_cancel_right _ _).symm

theorem upper_lower (hf : InvAt 2 (Gamma0 N) f) (hm : 0 < m) (d b : ℤ)
    (h : (N : ℤ) ∣ (m : ℤ)^3 * d^2) :
    (f ∣[(2 : ℤ)] Umat (b/m)) ∣[(2 : ℤ)] lower ((m : ℤ)^2*d) =
      (f ∣[(2 : ℤ)] lower ((m : ℤ)^2*d)) ∣[(2 : ℤ)] Umat (b/m) := by
  let t := (m : ℤ)^2*d
  let U := Umat (b/m)
  let L := lower t
  have hdet : (U * L).det.val = (L * U).det.val := by
    simp only [map_mul, Units.val_mul, mul_comm]
  obtain ⟨γ,e,he⟩ := factor_qsl (1 + b*m*d + (b*m*d)^2) (-(b^2)*d)
    (b * ((m : ℤ)^3*d^2)) (1 - b*m*d) hdet (by
      have hq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      dsimp only [U,L,t]
      rw [Units.val_mul, Units.val_mul, val_U, val_lower, mul_fin_two, mul_fin_two, mul_fin_two]
      push_cast
      apply congr_two <;> field_simp <;> ring)
  have hγ : γ ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    rw [he]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_of_dvd_right h b)
  rw [← SlashAction.slash_mul, ← SlashAction.slash_mul, e, SlashAction.slash_mul,
    hf.qsl_slash _ hγ]

theorem upper_move (hf : InvAt 2 (Gamma0 N) f) (hm : 0 < m)
    (hT : N = T*m) (ht : m^2 ∣ T) (x b : ℕ) :
    move T (f ∣[(2 : ℤ)] Umat (b/m)) x = (move T f x) ∣[(2 : ℤ)] Umat (b/m) := by
  obtain ⟨d, hd⟩ := ht
  rw [move, move, hd, Nat.cast_mul, Nat.cast_pow, mul_assoc, ← Int.cast_natCast (R := ℚ) b]
  refine upper_lower hf hm _ _ ?_
  rw [hT, hd]
  push_cast
  exact ⟨(d : ℤ) * x^2, by ring⟩

end EffectiveBSD.Level
