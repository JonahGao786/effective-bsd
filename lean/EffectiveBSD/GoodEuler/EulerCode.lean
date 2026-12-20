/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.PrimeArithmetic
import EffectiveBSD.GoodEuler.FiniteTrace

/-!
# Primitive recursive incomplete Dirichlet coefficients

For a prime p dividing the raw integral discriminant we omit the entire
local factor. Otherwise we use the recurrence a₀=1, a₁=t,
aₖ₊₂=t aₖ₊₁-p aₖ, with t obtained by counting points over the residue field.
-/

namespace EffectiveBSD.GoodEuler

open ZCode RationalPoints

def step (z : ZCode × ℕ) (v : ZCode × ZCode) : ZCode × ZCode :=
  (trim (sub (mul z.1 v.1) (mul (lit z.2) v.2)), v.1)

def sequence (z : ZCode × ℕ) : ℕ → ZCode × ZCode
  | 0 => (lit 1, lit 0)
  | k+1 => step z (sequence z k)

theorem prim_step : Primrec₂ step :=
  Primrec₂.mk ((prim_trim.comp (prim_sub.comp
    (prim_mul.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
    (prim_mul.comp (prim_lit.comp (Primrec.snd.comp .fst)) (Primrec.snd.comp .snd)))).pair
    (Primrec.fst.comp .snd))

theorem prim_sequence : Primrec₂ sequence := by
  have hs : Primrec₂ fun z (t : ℕ × ZCode × ZCode) => step z t.2 :=
    Primrec₂.mk (prim_step.comp .fst (Primrec.snd.comp .snd))
  refine (Primrec.nat_rec (.const (lit 1, lit 0)) hs).of_eq ?_
  intro z k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step z) ih

theorem sequence_succ (z : ZCode × ℕ) (k : ℕ) :
    val (sequence z (k+1)).1 =
      val z.1 * val (sequence z k).1 - z.2 * val (sequence z k).2 := by
  simp [sequence, step]

def powerCode (z : ZModel × ℕ) (k : ℕ) : ZCode :=
  bif excluded z.1 z.2 then (if k = 0 then lit 1 else lit 0)
  else (sequence (traceCode z.1 z.2, z.2) k).1

theorem prim_powerCode : Primrec₂ powerCode := by
  apply Primrec₂.mk
  have c : Primrec fun z : (ZModel × ℕ) × ℕ => z.1.1 := Primrec.fst.comp .fst
  have p : Primrec fun z : (ZModel × ℕ) × ℕ => z.1.2 := Primrec.snd.comp .fst
  exact Primrec.cond (prim_excluded.comp c p)
    (Primrec.ite (Primrec.eq.comp .snd (.const 0)) (.const _) (.const _))
    (Primrec.fst.comp (prim_sequence.comp ((prim_traceCode.comp c p).pair p) .snd))

@[simp] theorem powerCode_zero (z : ZModel × ℕ) : powerCode z 0 = lit 1 := by
  cases he : excluded z.1 z.2 <;> simp [powerCode, he, sequence]

def term (z : ZModel × ℕ) (p : ℕ) : ZCode :=
  bif dvdTest p z.2 && primeTest p then powerCode (z.1,p) (exponent z.2 p) else lit 1

theorem prim_term : Primrec₂ term := by
  apply Primrec₂.mk
  have c : Primrec fun z : (ZModel × ℕ) × ℕ => z.1.1 := Primrec.fst.comp .fst
  have n : Primrec fun z : (ZModel × ℕ) × ℕ => z.1.2 := Primrec.snd.comp .fst
  exact Primrec.cond (Primrec.and.comp (prim_dvdTest.comp .snd n) (prim_primeTest.comp .snd))
    (prim_powerCode.comp (c.pair .snd) (prim_exponent.comp n .snd)) (.const _)

def coeffCode (c : ZModel) (n : ℕ) : ZCode :=
  if n = 0 then lit 0 else productCode (term (c,n)) (n+1)

theorem prim_coeffCode : Primrec₂ coeffCode :=
  Primrec₂.mk (Primrec.ite (Primrec.eq.comp .snd (.const 0)) (.const _)
    ((prim_productCode prim_term).comp .id (Primrec.succ.comp .snd)))

def goodCoeff (m : Model) (n : ℕ) : ZCode := coeffCode (integralize m) n

theorem prim_goodCoeff : Primrec₂ goodCoeff :=
  Primrec₂.mk (prim_coeffCode.comp (prim_integralize.comp .fst) .snd)

theorem computable_goodCoeff : Computable₂ goodCoeff := prim_goodCoeff.to_comp

theorem term_eq (c : ZModel) {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    val (term (c,n) p) =
      if p ∈ n.primeFactors then val (powerCode (c,p) (n.factorization p)) else 1 := by
  have h : (dvdTest p n && primeTest p) = true ↔ p ∈ n.primeFactors := by
    rw [Bool.and_eq_true_iff, dvdTest_iff, primeTest_iff, Nat.mem_primeFactors_of_ne_zero hn, and_comm]
  by_cases hp : p ∈ n.primeFactors
  · have he := exponent_eq hn (Nat.mem_primeFactors.mp hp).1
    simp only [term, (h.mpr hp), Bool.cond_true, he, ite_eq_left hp]
  · simp [term, Bool.eq_false_iff.mpr (mt h.mp hp), hp]

theorem coeffCode_eq (c : ZModel) {n : ℕ} (hn : n ≠ 0) :
    val (coeffCode c n) = ∏ p ∈ n.primeFactors, val (powerCode (c,p) (n.factorization p)) := by
  have hs : ((Finset.range (n+1)).filter fun p => p ∈ n.primeFactors) = n.primeFactors := by
    ext p
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
    exact Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.mem_primeFactors.mp hp).2.1)
  rw [coeffCode, ite_eq_right hn, val_productCode]
  simp_rw [term_eq c hn]
  rw [← Finset.prod_filter, hs]

theorem goodCoeff_eq (m : Model) {n : ℕ} (hn : n ≠ 0) :
    val (goodCoeff m n) =
      ∏ p ∈ n.primeFactors, val (powerCode (integralize m,p) (n.factorization p)) :=
  coeffCode_eq _ hn

end EffectiveBSD.GoodEuler
