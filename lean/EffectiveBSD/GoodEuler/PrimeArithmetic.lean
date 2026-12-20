/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.SignedCode
import EffectiveBSD.RationalPoints.BoundedSearch
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Primitive recursive prime tests, exponents and signed finite products. -/

namespace EffectiveBSD.GoodEuler

open ZCode EffectiveBSD.RationalPoints

def dvdTest (d n : ℕ) : Bool := decide (n % d = 0)

def divisorHit (n d : ℕ) : Bool := decide (2 ≤ d) && dvdTest d n

def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && !(boundedAny (divisorHit n) n)

def exponentHit (z : ℕ × ℕ) (i : ℕ) : Bool := dvdTest (z.2 ^ (i+1)) z.1

def exponent (n p : ℕ) : ℕ := boundedCount (exponentHit (n,p)) n

theorem prim_dvdTest : Primrec₂ dvdTest :=
  Primrec₂.mk ((Primrec.eq.comp (Primrec.nat_mod.comp .snd .fst) (.const 0)).decide)

theorem prim_divisorHit : Primrec₂ divisorHit :=
  Primrec₂.mk (Primrec.and.comp ((Primrec.nat_le.comp (.const 2) .snd).decide)
    (prim_dvdTest.comp .snd .fst))

theorem prim_primeTest : Primrec primeTest :=
  Primrec.and.comp ((Primrec.nat_le.comp (.const 2) .id).decide)
    (Primrec.not.comp ((prim_boundedAny prim_divisorHit).comp .id .id))

theorem prim_exponentHit : Primrec₂ exponentHit :=
  Primrec₂.mk (prim_dvdTest.comp
    (prim_nat_pow.comp (Primrec.snd.comp .fst) (Primrec.succ.comp .snd)) (Primrec.fst.comp .fst))

theorem prim_exponent : Primrec₂ exponent :=
  Primrec₂.mk ((prim_boundedCount prim_exponentHit).comp .id .fst)

theorem dvdTest_iff (d n : ℕ) : dvdTest d n = true ↔ d ∣ n := by
  rw [dvdTest, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]

theorem primeTest_iff (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  rw [primeTest, Bool.and_eq_true_iff, decide_eq_true_eq, Nat.prime_def_lt']
  refine and_congr_right fun _ => ?_
  have h : (!boundedAny (divisorHit n) n) = true ↔
      ¬ (∃ i < n, 2 ≤ i ∧ i ∣ n) := by
    simp [← Bool.not_eq_true, boundedAny_iff, divisorHit, dvdTest_iff]
  rw [h]
  exact ⟨fun h i hi hlt hd => h ⟨i,hlt,hi,hd⟩, fun h ⟨i,hlt,hi,hd⟩ => h i hi hlt hd⟩

theorem exponent_eq {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    exponent n p = n.factorization p := by
  have h : ((Finset.range n).filter fun i => exponentHit (n,p) i = true) =
      Finset.range (n.factorization p) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, exponentHit, dvdTest_iff,
      hp.pow_dvd_iff_le_factorization hn]
    have hl := Nat.factorization_lt p hn
    omega
  rw [exponent, boundedCount_eq, h, Finset.card_range]

def productCode (f : ℕ → ZCode) : ℕ → ZCode
  | 0 => lit 1
  | i+1 => trim (mul (productCode f i) (f i))

theorem prim_productCode {α : Type} [Primcodable α] {f : α → ℕ → ZCode}
    (hf : Primrec₂ f) : Primrec₂ fun a n => productCode (f a) n := by
  let step := fun (a : α) (z : ℕ × ZCode) => trim (mul z.2 (f a z.1))
  have hs : Primrec₂ step := Primrec₂.mk (prim_trim.comp
    (prim_mul.comp (Primrec.snd.comp .snd) (hf.comp .fst (Primrec.fst.comp .snd))))
  refine (Primrec.nat_rec (.const (lit 1)) hs).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => step a (n,t)) ih

theorem val_productCode (f : ℕ → ZCode) (n : ℕ) :
    val (productCode f n) = ∏ i ∈ Finset.range n, val (f i) := by
  induction n with
  | zero => simp [productCode]
  | succ n ih => rw [productCode, val_trim, val_mul, ih, Finset.prod_range_succ]

end EffectiveBSD.GoodEuler
