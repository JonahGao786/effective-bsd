/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Log

/-!
# A numerical rank and primary order test for a variable prime

The input consists of the prime, the level index, two torsion orders,
the number of rational classes, and two successive Selmer orders.
-/

namespace EffectiveBSD.Kummer

theorem primrec_natLog : Primrec₂ Nat.log := by
  have hpow : Primrec₂ (fun m n : ℕ => m ^ n) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hre : PrimrecRel (fun x : ℕ × ℕ => fun j : ℕ => x.1 ^ j ≤ x.2) :=
    Primrec.nat_le.comp (hpow.comp (Primrec.fst.comp .fst) .snd) (Primrec.snd.comp .fst)
  have hb : PrimrecPred (fun x : ℕ × ℕ => 1 < x.1) := Primrec.nat_lt.comp (.const 1) .fst
  unfold Primrec₂
  refine (Primrec.ite hb (Primrec.nat_findGreatest .snd hre) (Primrec.const 0)).of_eq ?_
  rintro ⟨p, n⟩
  dsimp only
  by_cases h : 1 < p
  · rw [ite_eq_left h]
    by_cases hn : n = 0
    · subst n
      rw [Nat.log_zero_right]
      rfl
    apply Nat.le_antisymm
    · exact (Nat.le_log_iff_pow_le h hn).mpr
        (Nat.findGreatest_spec (P := fun i => p ^ i ≤ n) (Nat.zero_le n)
          (show p ^ 0 ≤ n by rw [pow_zero]; exact Nat.one_le_iff_ne_zero.mpr hn))
    · exact Nat.le_findGreatest (Nat.log_le_self p n) (Nat.pow_log_le_self p hn)
  · rw [ite_eq_right h, Nat.log_of_left_le_one (le_of_not_gt h)]

abbrev StepInput := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The level index j compares the powers with exponents j and j+1.
The quantities t and u are torsion at p and at p^(j+1), respectively. -/
def primeStep (z : StepInput) : Option (ℕ × ℕ) :=
  let (p, j, t, u, c, a, b) := z
  if 0 < b then
    if t * b < p * c * a then
      let r := Nat.log p (b / a)
      some (r, b / ((p ^ (j + 1)) ^ r * u))
    else none
  else none

theorem primrec_primeStep : Primrec primeStep := by
  have hp : Primrec (fun z : StepInput => z.1) := .fst
  have hj : Primrec (fun z : StepInput => z.2.1) := Primrec.fst.comp .snd
  have ht : Primrec (fun z : StepInput => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have h3 : Primrec (fun z : StepInput => z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have hu := Primrec.fst.comp h3
  have h4 := Primrec.snd.comp h3
  have hc := Primrec.fst.comp h4
  have h5 := Primrec.snd.comp h4
  have ha := Primrec.fst.comp h5
  have hb := Primrec.snd.comp h5
  have htest := Primrec.nat_lt.comp (Primrec.nat_mul.comp ht hb)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp hp hc) ha)
  have hpow : Primrec₂ (fun m n : ℕ => m ^ n) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hr := primrec_natLog.comp hp (Primrec.nat_div.comp hb ha)
  have hn := hpow.comp hp (Primrec.succ.comp hj)
  have hq := Primrec.nat_div.comp hb (Primrec.nat_mul.comp (hpow.comp hn hr) hu)
  exact Primrec.ite (Primrec.nat_lt.comp (.const 0) hb)
    (Primrec.ite htest (Primrec.option_some.comp (hr.pair hq)) (.const none)) (.const none)

end EffectiveBSD.Kummer
