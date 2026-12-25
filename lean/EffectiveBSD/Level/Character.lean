/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.Level.Hecke

/-!
# The lower character on the first residue class

Select the indices n ≡ 1 modulo m. Transport by n²x shows that every
lower translate of the projected form is a scalar multiple of it.
The scalar is the first Fourier coefficient of the lower translate.
Multiplication of the matrices then gives a character of ℤ/mℤ.
-/

noncomputable section

namespace EffectiveBSD.Level

open CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.RankCircuits.XL.Classic
open scoped MatrixGroups ModularForm

variable {N T m : ℕ}

theorem square_dvd (hT : N = T*m) (ht : m^2 ∣ T) : N ∣ T^2 := by
  have h : m ∣ T := (dvd_pow_self m (by decide : 2 ≠ 0)).trans ht
  rw [hT, sq]
  exact mul_dvd_mul_left _ h

section
variable [NeZero m]

theorem move_select {f : ℍ → ℂ} (hf : InvAt 2 (Gamma0 N) f)
    (hT : N = T*m) (ht : m^2 ∣ T) (x : ℕ) (r : ZMod m) :
    move T (selectQ 2 r f) x = selectQ 2 r (move T f x) := by
  rw [move, selectQ, rat_smul_slash (pos_lower _), SlashAction.sum_slash, selectQ]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [rat_smul_slash (pos_lower _)]
  exact congrArg (fun g : ℍ → ℂ => ZMod.stdAddChar (-(r*b)) • g)
    (upper_move hf (NeZero.pos m) hT ht x b.val)

variable [NeZero N] {A : Atlas} {F : CuspForm (Gamma0 N) 2}
  (h : Score F (fun n => (A.coeff n : ℂ)))
  (hT : N = T*m) (ht : m^2 ∣ T) (hm : 1 < m)

include h hT ht hm

theorem move_first (x : ℕ) :
    move T (selectQ 2 (1 : ZMod m) F) x =
      notes T F x 1 • selectQ 2 (1 : ZMod m) F := by
  have hF : HasQ 1 F (fun n => (A.coeff n : ℂ)) := h
  have hd := square_dvd hT ht
  rw [move_select (invAt F) hT ht]
  refine ((hasQ_move F hd x).select 2 (1 : ZMod m)).ext
    ((hF.select 2 (1 : ZMod m)).smul _) fun n => ?_
  by_cases hn : (n : ZMod m) = 1
  · have hn' : 0 < n := by
      let _ : Fact (1 < m) := ⟨hm⟩
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hn
    have he := notes_square h hd hn' x
    unfold notes at he ⊢
    rw [move_congr (invAt F) hT (x := n^2*x) (y := x) (by simp [hn]),
      move_congr (invAt F) hT (x := n*x) (y := x) (by simp [hn])] at he
    rw [ite_eq_left hn, ite_eq_left hn, he, mul_comm]
  · rw [ite_eq_right hn, ite_eq_right hn, mul_zero]

theorem notes_mul (x y : ℕ) :
    notes T F (x+y) 1 = notes T F x 1 * notes T F y 1 := by
  have hF : HasQ 1 F (fun n => (A.coeff n : ℂ)) := h
  have hn := hF.select_ne_zero 2 (1 : ZMod m) (n := 1) (by simp) (by simp)
  have he := move_first h hT ht hm (x+y)
  rw [move_add, move_first h hT ht hm x] at he
  have hc (c : ℂ) (f : ℍ → ℂ) : move T (c • f) y = c • move T f y :=
    rat_smul_slash (pos_lower _) _ _ _
  rw [hc, move_first h hT ht hm y, smul_smul] at he
  exact smul_left_injective ℂ hn he.symm

theorem notes_pow (x : ℕ) : notes T F x 1 = (notes T F 1 1)^x := by
  induction x with
  | zero =>
    have hF : HasQ 1 F (fun n => (A.coeff n : ℂ)) := h
    have he := (hasQ_move F (square_dvd hT ht) 0)
    rw [move_zero] at he
    simpa only [A.coeff_one, Int.cast_one, pow_zero] using he.unique hF one_pos 1
  | succ x ih =>
    rw [notes_mul h hT ht hm, ih, pow_succ]

theorem notes_period : (notes T F 1 1)^m = 1 := by
  rw [← notes_pow h hT ht hm]
  have he : notes T F m = notes T F 0 := by
    rw [notes, notes, move_congr (invAt F) hT (x := m) (y := 0) (by simp)]
  rw [he, notes_pow h hT ht hm, pow_zero]

end

end EffectiveBSD.Level
