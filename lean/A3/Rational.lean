/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Rational arithmetic represented by two nonnegative numerators and a positive denominator.
-/
import A3.Nat
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace EffectiveBSD.A3

abbrev RC := (ℕ × ℕ) × ℕ

namespace RC

noncomputable def val (r : RC) : ℝ :=
  ((r.1.1 : ℝ) - r.1.2) / ((r.2 : ℝ) + 1)

def ofNat (a : ℕ) : RC := ((a, 0), 0)

def invNat (a : ℕ) : RC := ((1 - (1 - a), 0), a - 1)

def neg (r : RC) : RC := ((r.1.2, r.1.1), r.2)

def add (r s : RC) : RC :=
  ((r.1.1 * (s.2 + 1) + s.1.1 * (r.2 + 1), r.1.2 * (s.2 + 1) + s.1.2 * (r.2 + 1)),
    (r.2 + 1) * (s.2 + 1) - 1)

def mul (r s : RC) : RC :=
  ((r.1.1 * s.1.1 + r.1.2 * s.1.2, r.1.1 * s.1.2 + r.1.2 * s.1.1),
    (r.2 + 1) * (s.2 + 1) - 1)

def size (r : RC) : ℕ := r.1.1 + r.1.2

@[simp] theorem val_ofNat (a : ℕ) : val (ofNat a) = a := by simp [val, ofNat]

@[simp] theorem val_invNat (a : ℕ) : val (invNat a) = (a : ℝ)⁻¹ := by
  cases a <;> simp [val, invNat]

@[simp] theorem val_neg (r : RC) : val (neg r) = -val r := by
  simp only [val, neg]
  ring

theorem den_mul (a b : ℕ) :
    (((a + 1) * (b + 1) - 1 : ℕ) : ℝ) + 1 = ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
  have h : 1 ≤ (a + 1) * (b + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.cast_sub h]
  push_cast
  ring

@[simp] theorem val_add (r s : RC) : val (add r s) = val r + val s := by
  simp only [val, add, den_mul]
  push_cast
  field_simp
  ring

@[simp] theorem val_mul (r s : RC) : val (mul r s) = val r * val s := by
  simp only [val, mul, den_mul]
  push_cast
  field_simp
  ring

theorem val_le_size (r : RC) : |val r| ≤ (size r : ℝ) := by
  rw [val, size, abs_div, abs_of_nonneg (by positivity : 0 ≤ (r.2 : ℝ) + 1)]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  rw [Nat.cast_add]
  have h : |(r.1.1 : ℝ) - r.1.2| ≤ (r.1.1 : ℝ) + r.1.2 :=
    abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) r.1.1],
      by linarith [Nat.cast_nonneg (α := ℝ) r.1.2]⟩
  exact h.trans (le_mul_of_one_le_right (by positivity) (by simp))

theorem comp_ofNat : Computable ofNat :=
  (Computable.id.pair (.const 0)).pair (.const 0)

theorem comp_invNat : Computable invNat :=
  ((nsub (.const 1) (nsub (.const 1) .id)).pair (.const 0)).pair (nsub .id (.const 1))

theorem comp_neg : Computable neg :=
  ((Computable.snd.comp .fst).pair (Computable.fst.comp .fst)).pair .snd

theorem comp_size : Computable size :=
  nadd (Computable.fst.comp .fst) (Computable.snd.comp .fst)

theorem comp_add : Computable₂ add := by
  have a : Computable (fun x : RC × RC => x.1.1.1) := Computable.fst.comp (Computable.fst.comp .fst)
  have b : Computable (fun x : RC × RC => x.1.1.2) := Computable.snd.comp (Computable.fst.comp .fst)
  have c : Computable (fun x : RC × RC => x.2.1.1) := Computable.fst.comp (Computable.fst.comp .snd)
  have d : Computable (fun x : RC × RC => x.2.1.2) := Computable.snd.comp (Computable.fst.comp .snd)
  have e : Computable (fun x : RC × RC => x.1.2 + 1) := nadd (Computable.snd.comp .fst) (.const 1)
  have f : Computable (fun x : RC × RC => x.2.2 + 1) := nadd (Computable.snd.comp .snd) (.const 1)
  exact ((nadd (nmul a f) (nmul c e)).pair
    (nadd (nmul b f) (nmul d e))).pair (nsub (nmul e f) (.const 1))

theorem comp_mul : Computable₂ mul := by
  have a : Computable (fun x : RC × RC => x.1.1.1) := Computable.fst.comp (Computable.fst.comp .fst)
  have b : Computable (fun x : RC × RC => x.1.1.2) := Computable.snd.comp (Computable.fst.comp .fst)
  have c : Computable (fun x : RC × RC => x.2.1.1) := Computable.fst.comp (Computable.fst.comp .snd)
  have d : Computable (fun x : RC × RC => x.2.1.2) := Computable.snd.comp (Computable.fst.comp .snd)
  have e : Computable (fun x : RC × RC => x.1.2 + 1) := nadd (Computable.snd.comp .fst) (.const 1)
  have f : Computable (fun x : RC × RC => x.2.2 + 1) := nadd (Computable.snd.comp .snd) (.const 1)
  exact ((nadd (nmul a c) (nmul b d)).pair
    (nadd (nmul a d) (nmul b c))).pair (nsub (nmul e f) (.const 1))

end RC

end EffectiveBSD.A3
