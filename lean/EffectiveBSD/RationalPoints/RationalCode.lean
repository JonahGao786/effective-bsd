/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Effective arithmetic for rational points. Each code (p,m,d) denotes
(p - m) / (d + 1). Distinct codes can denote the same rational.
-/
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EffectiveBSD.RationalPoints

abbrev QCode := ℕ × ℕ × ℕ

namespace QCode

def den (q : QCode) := q.2.2 + 1

def val (q : QCode) : ℚ := ((q.1 : ℚ) - q.2.1) / den q

def lit (n : ℕ) : QCode := (n, 0, 0)

def frac (p m d : ℕ) : QCode := (p, m, d - 1)

def neg (q : QCode) : QCode := (q.2.1, q.1, q.2.2)

def add (p q : QCode) : QCode :=
  frac (p.1 * den q + q.1 * den p) (p.2.1 * den q + q.2.1 * den p) (den p * den q)

def sub (p q : QCode) : QCode := add p (neg q)

def mul (p q : QCode) : QCode :=
  frac (p.1 * q.1 + p.2.1 * q.2.1) (p.1 * q.2.1 + p.2.1 * q.1) (den p * den q)

def inv (p : QCode) : QCode :=
  if p.1 = p.2.1 then lit 0
  else if p.2.1 < p.1 then frac (den p) 0 (p.1-p.2.1)
  else frac 0 (den p) (p.2.1-p.1)

def div (p q : QCode) : QCode := mul p (inv q)

def eqb (p q : QCode) : Bool :=
  decide (p.1 * den q + q.2.1 * den p = q.1 * den p + p.2.1 * den q)

theorem den_pos (q : QCode) : 0 < den q := Nat.succ_pos _

theorem den_ne (q : QCode) : (den q : ℚ) ≠ 0 := by exact_mod_cast (den_pos q).ne'

@[simp] theorem val_lit (n : ℕ) : val (lit n) = n := by simp [val, lit, den]

theorem val_frac (p m d : ℕ) (hd : 0 < d) :
    val (frac p m d) = ((p : ℚ) - m) / d := by
  simp [val, frac, den, Nat.sub_add_cancel hd]

@[simp] theorem val_neg (q : QCode) : val (neg q) = -val q := by
  unfold val neg den
  dsimp
  rw [← neg_sub, neg_div]

@[simp] theorem val_add (p q : QCode) : val (add p q) = val p + val q := by
  rw [add, val_frac _ _ _ (Nat.mul_pos (den_pos p) (den_pos q))]
  unfold val
  push_cast
  have hp := den_ne p
  have hq := den_ne q
  field_simp
  ring

@[simp] theorem val_sub (p q : QCode) : val (sub p q) = val p - val q := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem val_mul (p q : QCode) : val (mul p q) = val p * val q := by
  rw [mul, val_frac _ _ _ (Nat.mul_pos (den_pos p) (den_pos q))]
  unfold val
  push_cast
  rw [div_mul_div_comm]
  ring

@[simp] theorem val_inv (p : QCode) : val (inv p) = (val p)⁻¹ := by
  unfold inv
  split
  next h => simp [val, h, lit]
  next h =>
    split
    next hlt =>
      rw [val_frac _ _ _ (by omega), val, inv_div]
      simp [Nat.cast_sub hlt.le]
    next hlt =>
      have hp : p.1 < p.2.1 := by omega
      rw [val_frac _ _ _ (by omega), val, inv_div]
      simp only [Nat.cast_zero, zero_sub, Nat.cast_sub hp.le, neg_div,
        ← neg_sub (p.2.1 : ℚ) (p.1 : ℚ), div_neg]

@[simp] theorem val_div (p q : QCode) : val (div p q) = val p / val q := by
  simp [div, div_eq_mul_inv]

@[simp] theorem eqb_iff (p q : QCode) : eqb p q = true ↔ val p = val q := by
  rw [eqb, decide_eq_true_eq, val, val, div_eq_div_iff (den_ne p) (den_ne q)]
  constructor
  · intro h
    have h' : (p.1 : ℚ) * den q + q.2.1 * (den p : ℚ) =
        q.1 * (den p : ℚ) + p.2.1 * (den q : ℚ) := by exact_mod_cast h
    linear_combination h'
  · intro h
    have h' : (p.1 : ℚ) * den q + q.2.1 * (den p : ℚ) =
        q.1 * (den p : ℚ) + p.2.1 * (den q : ℚ) := by linear_combination h
    exact_mod_cast h'

def ofRat (r : ℚ) : QCode := frac r.num.toNat (-r.num).toNat r.den

@[simp] theorem val_ofRat (r : ℚ) : val (ofRat r) = r := by
  rw [ofRat, val_frac _ _ _ r.den_pos]
  have h : (r.num.toNat : ℤ) - ((-r.num).toNat : ℤ) = r.num := by omega
  have h' : (r.num.toNat : ℚ) - ((-r.num).toNat : ℚ) = r.num := by exact_mod_cast h
  rw [h', Rat.num_div_den]

theorem prim_den : Primrec den := Primrec.succ.comp (Primrec.snd.comp .snd)

theorem prim_neg : Primrec neg :=
  (Primrec.fst.comp .snd).pair (Primrec.fst.pair (Primrec.snd.comp .snd))

theorem prim_frac {α : Type} [Primcodable α] {p m d : α → ℕ}
    (hp : Primrec p) (hm : Primrec m) (hd : Primrec d) :
    Primrec fun x => frac (p x) (m x) (d x) :=
  hp.pair (hm.pair (Primrec.nat_sub.comp hd (.const 1)))

theorem prim_add : Primrec₂ add := by
  apply Primrec₂.mk
  have l : Primrec fun p : QCode × QCode => p.1.1 := Primrec.fst.comp .fst
  have r : Primrec fun p : QCode × QCode => p.2.1 := Primrec.fst.comp .snd
  have m : Primrec fun p : QCode × QCode => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp .fst)
  have n : Primrec fun p : QCode × QCode => p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  exact prim_frac
    (Primrec.nat_add.comp (Primrec.nat_mul.comp l (prim_den.comp .snd))
      (Primrec.nat_mul.comp r (prim_den.comp .fst)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp m (prim_den.comp .snd))
      (Primrec.nat_mul.comp n (prim_den.comp .fst)))
    (Primrec.nat_mul.comp (prim_den.comp .fst) (prim_den.comp .snd))

theorem prim_sub : Primrec₂ sub :=
  Primrec₂.mk (prim_add.comp .fst (prim_neg.comp .snd))

theorem prim_mul : Primrec₂ mul := by
  apply Primrec₂.mk
  have l : Primrec fun p : QCode × QCode => p.1.1 := Primrec.fst.comp .fst
  have r : Primrec fun p : QCode × QCode => p.2.1 := Primrec.fst.comp .snd
  have m : Primrec fun p : QCode × QCode => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp .fst)
  have n : Primrec fun p : QCode × QCode => p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  exact prim_frac
    (Primrec.nat_add.comp (Primrec.nat_mul.comp l r) (Primrec.nat_mul.comp m n))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp l n) (Primrec.nat_mul.comp m r))
    (Primrec.nat_mul.comp (prim_den.comp .fst) (prim_den.comp .snd))

theorem prim_inv : Primrec inv := by
  have m : Primrec fun p : QCode => p.2.1 := Primrec.fst.comp .snd
  exact Primrec.ite (Primrec.eq.comp .fst m) (.const _)
    (Primrec.ite (Primrec.nat_lt.comp m .fst)
      (prim_frac prim_den (.const 0) (Primrec.nat_sub.comp .fst m))
      (prim_frac (.const 0) prim_den (Primrec.nat_sub.comp m .fst)))

theorem prim_div : Primrec₂ div :=
  Primrec₂.mk (prim_mul.comp .fst (prim_inv.comp .snd))

theorem prim_eqb : Primrec₂ eqb := by
  apply Primrec₂.mk
  have l : Primrec fun p : QCode × QCode => p.1.1 := Primrec.fst.comp .fst
  have r : Primrec fun p : QCode × QCode => p.2.1 := Primrec.fst.comp .snd
  have m : Primrec fun p : QCode × QCode => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp .fst)
  have n : Primrec fun p : QCode × QCode => p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  exact (Primrec.eq.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp l (prim_den.comp .snd))
      (Primrec.nat_mul.comp n (prim_den.comp .fst)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp r (prim_den.comp .fst))
      (Primrec.nat_mul.comp m (prim_den.comp .snd)))).decide

end QCode
end EffectiveBSD.RationalPoints
