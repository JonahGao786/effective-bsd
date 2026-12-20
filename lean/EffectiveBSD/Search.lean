/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Stopping
import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.Find

namespace EffectiveBSD

/-- The search is executable. The proof of termination has no computational role. -/
def first {β : Type} (f : ℕ → Option β) (h : ∃ i, (f i).isSome = true) : β :=
  (f (Nat.find h)).get (Nat.find_spec h)

theorem first_spec {β : Type} (f : ℕ → Option β) (h : ∃ i, (f i).isSome = true) :
    f (Nat.find h) = some (first f h) := by
  exact (Option.some_get (Nat.find_spec h)).symm

/-- A uniform search theorem. Outputs need not stay present at later stages. -/
theorem computable_of_stages {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → ℕ → Option β} {g : α → β} (hf : Computable₂ f)
    (sound : ∀ x i b, f x i = some b → b = g x)
    (complete : ∀ x, ∃ i b, f x i = some b) : Computable g := by
  refine (Partrec.rfindOpt hf).of_eq_tot fun x => ?_
  have h : (Nat.rfindOpt (f x)).Dom := Nat.rfindOpt_dom.mpr (complete x)
  obtain ⟨i, hi⟩ := Nat.rfindOpt_spec (f := f x) (a := (Nat.rfindOpt (f x)).get h) ⟨h, rfl⟩
  exact ⟨h, sound x i _ hi⟩

namespace Descent

def Data.search (d : Data) (h : ∃ i, (d.stage i).isSome = true) : ℕ :=
  first d.stage h

theorem Models.search_eq {d : Data} {r : ℕ} (m : Models d r) :
    d.search m.witness = r :=
  m.sound (first_spec d.stage m.witness)

theorem primrec_log2 : Primrec Nat.log2 := by
  have hp : Primrec₂ (fun m n : ℕ => m ^ n) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hrel : PrimrecRel (fun n j : ℕ => 2^j ≤ n) :=
    Primrec.nat_le.comp (hp.comp (.const 2) .snd) .fst
  refine (Primrec.nat_findGreatest Primrec.id hrel).of_eq (fun n => ?_)
  by_cases h : n = 0
  · subst n
    rfl
  apply Nat.le_antisymm
  · exact (Nat.le_log2 h).mpr
      (Nat.findGreatest_spec (P := fun i => 2^i ≤ n) (Nat.zero_le n)
        (show 2^0 ≤ n by simp; omega))
  · exact Nat.le_findGreatest (Nat.log2_le_self n) (Nat.log2_self_le h)

/-- The entire one-step test, including the division and logarithm, is
primitive recursive in the four input counts. -/
theorem primrec_hit :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ => hit p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have ht : Primrec (fun p : ℕ × ℕ × ℕ × ℕ => p.1) := .fst
  have hc : Primrec (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp .snd
  have ha : Primrec (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have hb : Primrec (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have hcnd := Primrec.nat_lt.comp (Primrec.nat_mul.comp ht hb)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) hc) ha)
  refine (Primrec.ite hcnd (Primrec.option_some.comp
    (primrec_log2.comp (Primrec.nat_div.comp hb ha))) (Primrec.const none)).of_eq ?_
  intro p
  simp [hit, accepts]

/-- Computability of the output from uniform computability of the three
counts. This does not assert that the geometric inputs have been implemented. -/
theorem computable_rank {α : Type} [Primcodable α] {D : α → Data} {r : α → ℕ}
    (hm : ∀ x, Models (D x) (r x))
    (ht : Computable fun x => (D x).torsion)
    (hc : Computable₂ fun x i => (D x).classes i)
    (hs : Computable₂ fun x i => (D x).selmer i) :
    Computable r := by
  have hstage : Computable₂ (fun x i => (D x).stage i) :=
    primrec_hit.to_comp.comp ((ht.comp .fst).pair
      (hc.pair (hs.pair (hs.comp .fst (Primrec.succ.to_comp.comp .snd)))))
  apply computable_of_stages hstage
  · exact fun x _ _ h => (hm x).sound h
  · intro x
    obtain ⟨i, hi⟩ := (hm x).eventually
    exact ⟨i, r x, hi i (Nat.le_refl i)⟩

end Descent
end EffectiveBSD
