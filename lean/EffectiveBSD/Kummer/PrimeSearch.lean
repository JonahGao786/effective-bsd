/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Kummer.PrimeStep
import EffectiveBSD.Search
import EffectiveBSD.Kummer.ClassAlgorithm
import EffectiveBSD.Kummer.Successive

/-!
# Computability of the rank and of one primary order

The prime can depend on the input. The theorem does not give a test
for whether further primes divide the order of Sha.
-/

namespace EffectiveBSD.Kummer

open SAV AddCommGroup

theorem primeStep_eq_some_iff (p j t u c a b : ℕ) (y : ℕ × ℕ) :
    primeStep (p, j, t, u, c, a, b) = some y ↔
      (0 < b ∧ t * b < p * c * a) ∧
        (Nat.log p (b / a), b / ((p ^ (j + 1)) ^ Nat.log p (b / a) * u)) = y := by
  by_cases h : 0 < b <;> by_cases h' : t * b < p * c * a <;> simp [primeStep, h, h']

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (K : Type) [Field K] [NumberField K] [Algebra k K]

section

variable (points : ℕ → A.Point K)

noncomputable def stepInput (p j : ℕ) : StepInput :=
  (p, j, Nat.card (killed (A.Point K) p), Nat.card (killed (A.Point K) (p ^ (j+1))),
    initialClasses (A.Point K) points p j, Nat.card (A.Sel K (p ^ j)),
    Nat.card (A.Sel K (p ^ (j+1))))

omit [NumberField k] in
theorem stepInput_iff (p j : ℕ) (y : ℕ × ℕ) :
    primeStep (stepInput A K points p j) = some y ↔
      Step A K p j (initialClasses (A.Point K) points p j) ∧
        (rankFromStep A K p j, primaryFromStep A K p j) = y :=
  primeStep_eq_some_iff _ _ _ _ _ _ _ _

variable [Module.Finite ℤ (A.Point K)]

theorem stepInput_sound {p : ℕ} (hp : p.Prime) (j : ℕ) (y : ℕ × ℕ)
    (h : primeStep (stepInput A K points p j) = some y) :
    y = (Module.finrank ℤ (A.Point K), Nat.card (primaryComponent (A.Sha K) p)) := by
  obtain ⟨hs, rfl⟩ := (stepInput_iff A K points p j y).mp h
  obtain ⟨u, hu⟩ := exists_separate A K hp.pos
  have hc := initialClasses_le (A.Point K) points hp.pos j
  rw [mul_comm] at hc
  have sep : Separate p (fun i => u (Fin.castLE hc i)) :=
    fun i l hil => Fin.castLE_injective hc (hu _ _ hil)
  exact Prod.ext_iff.mpr (step_sound A K hp _ sep hs)

theorem stepInput_complete {p : ℕ} (hp : p.Prime)
    [Finite (primaryComponent (A.Sha K) p)] (hpoints : Function.Surjective points) :
    ∃ i y, primeStep (stepInput A K points p i) = some y := by
  obtain ⟨N, hn⟩ := step_complete A K hp
  obtain ⟨M, hm⟩ := initialClasses_exhaust (A.Point K) points hpoints hp.pos
  refine ⟨max N M, _, (stepInput_iff A K points p _ _).mpr ⟨?_, rfl⟩⟩
  rw [hm _ (le_max_right N M), mul_comm]
  exact hn _ (le_max_left N M)

end

variable {α : Type} [Primcodable α]

/-- The effective inputs for the prime p x consist of a divisibility
test on point indices and uniform counts of torsion and Selmer orders
at its powers. The input encoding can include the prime. -/
theorem computable_rank_primary (F : α → AbVar k) (p : α → ℕ)
    (hc : Computable p) (hp : ∀ x, (p x).Prime)
    [∀ x, Module.Finite ℤ ((F x).Point K)]
    [∀ x, Finite (primaryComponent ((F x).Sha K) (p x))]
    (points : ∀ x, ℕ → (F x).Point K)
    (hpoints : ∀ x, Function.Surjective (points x))
    (D : α → ℕ × ℕ → Bool) (hD : Computable₂ D)
    (hd : ∀ x i j, D x (i,j) = true ↔
      ∃ y : (F x).Point K, (p x) • y = points x i - points x j)
    (ht : Computable₂ fun x j => Nat.card (killed ((F x).Point K) (p x ^ j)))
    (hs : Computable₂ fun x j => Nat.card ((F x).Sel K (p x ^ j))) :
    Computable fun x => (Module.finrank ℤ ((F x).Point K),
      Nat.card (primaryComponent ((F x).Sha K) (p x))) := by
  have hcl : Computable₂ fun x j => initialClasses ((F x).Point K) (points x) (p x) j :=
    ((computable_distinctCount hD).comp .fst (Computable.succ.comp .snd)).of_eq
      (fun z => distinctCount_initialClasses (points z.1) (p z.1) (D z.1) (hd z.1) z.2)
  have ht' : Computable fun x => Nat.card (killed ((F x).Point K) (p x)) :=
    (ht.comp .id (.const 1)).of_eq (fun x => by simp)
  have hin : Computable₂ fun x => stepInput (F x) K (points x) (p x) :=
    (hc.comp .fst).pair (Computable.snd.pair ((ht'.comp .fst).pair
      ((ht.comp .fst (Computable.succ.comp .snd)).pair
        (hcl.pair (hs.pair (hs.comp .fst (Computable.succ.comp .snd)))))))
  apply computable_of_stages (f := fun x i =>
    primeStep (stepInput (F x) K (points x) (p x) i)) (primrec_primeStep.to_comp.comp hin)
  · exact fun x => stepInput_sound (F x) K (points x) (hp x)
  · exact fun x => stepInput_complete (F x) K (points x) (hp x) (hpoints x)

end EffectiveBSD.Kummer
