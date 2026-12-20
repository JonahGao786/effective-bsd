/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Integer arithmetic with primitive recursive signed natural codes. -/

namespace EffectiveBSD.GoodEuler

abbrev ZCode := ℕ × ℕ

theorem prim_nat_pow : Primrec₂ (fun m n : ℕ => m ^ n) := Primrec₂.unpaired'.1 Nat.Primrec.pow

namespace ZCode

def val (z : ZCode) : ℤ := (z.1 : ℤ) - z.2

def lit (n : ℕ) : ZCode := (n, 0)

def neg (z : ZCode) : ZCode := (z.2, z.1)

def add (z t : ZCode) : ZCode := (z.1 + t.1, z.2 + t.2)

def sub (z t : ZCode) : ZCode := add z (neg t)

def mul (z t : ZCode) : ZCode :=
  (z.1*t.1 + z.2*t.2, z.1*t.2 + z.2*t.1)

def trim (z : ZCode) : ZCode := (z.1 - z.2, z.2 - z.1)

def divides (p : ℕ) (z : ZCode) : Bool := decide (z.1 % p = z.2 % p)

theorem prim_lit : Primrec lit := Primrec.id.pair (.const 0)

theorem prim_neg : Primrec neg := Primrec.snd.pair .fst

theorem prim_add : Primrec₂ add :=
  Primrec₂.mk ((Primrec.nat_add.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd)))

theorem prim_sub : Primrec₂ sub :=
  Primrec₂.mk (prim_add.comp .fst (prim_neg.comp .snd))

theorem prim_mul : Primrec₂ mul := by
  apply Primrec₂.mk
  have l : Primrec fun p : ZCode × ZCode => p.1.1 := Primrec.fst.comp .fst
  have m : Primrec fun p : ZCode × ZCode => p.1.2 := Primrec.snd.comp .fst
  have r : Primrec fun p : ZCode × ZCode => p.2.1 := Primrec.fst.comp .snd
  have n : Primrec fun p : ZCode × ZCode => p.2.2 := Primrec.snd.comp .snd
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp l r) (Primrec.nat_mul.comp m n)).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp l n) (Primrec.nat_mul.comp m r))

theorem prim_trim : Primrec trim :=
  (Primrec.nat_sub.comp .fst .snd).pair (Primrec.nat_sub.comp .snd .fst)

theorem prim_divides : Primrec₂ divides :=
  Primrec₂.mk ((Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp .snd) .fst)
    (Primrec.nat_mod.comp (Primrec.snd.comp .snd) .fst)).decide)

@[simp] theorem val_lit (n : ℕ) : val (lit n) = n := by simp [lit, val]

@[simp] theorem val_neg (z : ZCode) : val (neg z) = -val z := by simp [neg, val]

@[simp] theorem val_add (z t : ZCode) : val (add z t) = val z + val t := by
  simp [add, val]
  ring

@[simp] theorem val_sub (z t : ZCode) : val (sub z t) = val z - val t := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem val_mul (z t : ZCode) : val (mul z t) = val z * val t := by
  simp [mul, val]
  ring

@[simp] theorem val_trim (z : ZCode) : val (trim z) = val z := by
  unfold val trim
  dsimp
  omega

theorem divides_iff_zmod (p : ℕ) (z : ZCode) :
    divides p z = true ↔ (val z : ZMod p) = 0 := by
  simp only [divides, decide_eq_true_eq, val, Int.cast_sub, Int.cast_natCast,
    sub_eq_zero, ZMod.natCast_eq_natCast_iff']

theorem divides_iff (p : ℕ) (z : ZCode) :
    divides p z = true ↔ (p : ℤ) ∣ val z := by
  rw [divides_iff_zmod, ZMod.intCast_zmod_eq_zero_iff_dvd]

end ZCode

end EffectiveBSD.GoodEuler
