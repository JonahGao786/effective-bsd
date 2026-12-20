/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Two executable bounded operations with uniform primitive recursive proofs.
-/
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace EffectiveBSD.RationalPoints

def boundedAny (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => bif p n then true else boundedAny p n

def boundedCount (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => bif p n then boundedCount p n + 1 else boundedCount p n

theorem boundedAny_iff (p : ℕ → Bool) (n : ℕ) :
    boundedAny p n = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [boundedAny]
  | succ n ih =>
    cases h : p n with
    | true =>
      exact iff_of_true (by simp [boundedAny, h]) ⟨n, Nat.lt_succ_self _, h⟩
    | false =>
      rw [boundedAny, h, Bool.cond_false, ih]
      refine ⟨fun ⟨i, hi, hp⟩ => ⟨i, by omega, hp⟩, ?_⟩
      rintro ⟨i, hi, hp⟩
      have hne : i ≠ n := by rintro rfl; simp [h] at hp
      exact ⟨i, by omega, hp⟩

theorem boundedCount_eq (p : ℕ → Bool) (n : ℕ) :
    boundedCount p n = ((Finset.range n).filter fun i => p i = true).card := by
  induction n with
  | zero => simp [boundedCount]
  | succ n ih =>
    rw [boundedCount, ih, Finset.range_add_one, Finset.filter_insert]
    cases h : p n <;> simp

variable {α : Type} [Primcodable α] {p : α → ℕ → Bool}

theorem prim_boundedAny (hp : Primrec₂ p) : Primrec₂ fun a n => boundedAny (p a) n := by
  let step := fun (a : α) (z : ℕ × Bool) => cond (p a z.1) true z.2
  have hs : Primrec₂ step := Primrec₂.mk (Primrec.cond
    (hp.comp .fst (Primrec.fst.comp .snd)) (.const true) (Primrec.snd.comp .snd))
  refine (Primrec.nat_rec (.const false) hs).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (cond (p a n) true) ih

theorem prim_boundedCount (hp : Primrec₂ p) : Primrec₂ fun a n => boundedCount (p a) n := by
  let step := fun (a : α) (z : ℕ × ℕ) => cond (p a z.1) (z.2 + 1) z.2
  have hs : Primrec₂ step := Primrec₂.mk (Primrec.cond
    (hp.comp .fst (Primrec.fst.comp .snd)) (Primrec.succ.comp (Primrec.snd.comp .snd))
    (Primrec.snd.comp .snd))
  refine (Primrec.nat_rec (.const 0) hs).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => step a (n,t)) ih

end EffectiveBSD.RationalPoints
