/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Kummer.Dyadic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Fair bounded search over the powers of two

At stage s, only rational point indices, exponents and proposed ranks at most
s may occur. Repetitions in a surjective point enumeration cause no problem.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

open SAV

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (K : Type) [Field K] [NumberField K] [Algebra k K]
  (points : ℕ → A.Point K)

/-- This is a finite test once the two cardinalities and divisibility of
differences in the point enumeration can be evaluated. -/
def Seen (s r : ℕ) : Prop :=
  r ≤ s ∧ ∃ e : Fin (s + 1),
    let n := 2 ^ (e.val + 1)
    Nat.card (A.Sel K n) < n ^ (r + 1) * Nat.card (killed (A.Point K) n) ∧
    ∃ u : Fin (n ^ r * Nat.card (killed (A.Point K) n)) → Fin (s + 1),
      Separate n (fun i => points (u i).val)

theorem seen_sound [Module.Finite ℤ (A.Point K)] [Finite (A.Sha K)] {s r : ℕ}
    (hs : Seen A K points s r) : Module.finrank ℤ (A.Point K) = r := by
  obtain ⟨_, e, hupper, u, hu⟩ := hs
  exact level_sound A K (n := 2 ^ (e.val + 1))
    ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) Nat.one_lt_two, hupper, _, hu⟩

theorem seen_complete [Module.Finite ℤ (A.Point K)] [Finite (A.Sha K)]
    (hpoints : Function.Surjective points) :
    ∃ s, Seen A K points s (Module.finrank ℤ (A.Point K)) := by
  let r := Module.finrank ℤ (A.Point K)
  obtain ⟨e, _, hupper, u, hu⟩ := (rank_iff_dyadic A K r).mp rfl
  choose b hb using fun i => hpoints (u i)
  let t := Finset.univ.sup b
  let s := max (max r e) t
  have hr : r ≤ s := (le_max_left r e).trans (le_max_left _ t)
  have he : e ≤ s := (le_max_right r e).trans (le_max_left _ t)
  have hle (i) : b i ≤ s :=
    (Finset.le_sup (f := b) (Finset.mem_univ i)).trans (le_max_right _ _)
  refine ⟨s, hr, ⟨e, Nat.lt_succ_of_le he⟩, hupper,
    fun i => ⟨b i, Nat.lt_succ_of_le (hle i)⟩, ?_⟩
  intro i j hij
  apply hu i j
  rw [← hb i, ← hb j]
  exact hij

/-- The arithmetic part of termination and correctness of the finite searches.
Only explicit upstream interfaces and coverage of the enumeration are assumed.
A computational realization still has to implement each test. -/
theorem rank_iff_seen_of_inputs (mw : MW) (sha : ShaFinite)
    (hpoints : Function.Surjective points) (r : ℕ) :
    Module.finrank ℤ (A.Point K) = r ↔ ∃ s, Seen A K points s r := by
  let _ := mw.fg A K
  let _ := sha.finite A K
  constructor
  · rintro rfl
    exact seen_complete A K points hpoints
  · rintro ⟨s, hs⟩
    exact seen_sound A K points hs

end EffectiveBSD.Kummer
