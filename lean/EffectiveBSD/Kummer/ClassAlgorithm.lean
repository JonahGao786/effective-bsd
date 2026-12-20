/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Kummer.QuotientClasses
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Set.Card

/-!
# Computing the number of rational classes

This procedure needs only the Boolean test for divisibility of differences.
No code for a Selmer class, group element, subgroup or quotient is required.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

/-- Does the class at position i occur at an index strictly below m? -/
def earlier (d : ℕ × ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => false
  | m + 1 => cond (d (i,m)) true (earlier d i m)

/-- Count a class at its first occurrence. Here m is a list length. -/
def distinctCount (d : ℕ × ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let t := distinctCount d m
    cond (earlier d m m) t (t + 1)

theorem earlier_iff (d : ℕ × ℕ → Bool) (i m : ℕ) :
    earlier d i m = true ↔ ∃ j < m, d (i,j) = true := by
  induction m with
  | zero => simp [earlier]
  | succ m ih =>
    rw [earlier]
    cases h : d (i,m) with
    | true => exact iff_of_true rfl ⟨m, Nat.lt_succ_self _, h⟩
    | false =>
      rw [Bool.cond_false, ih]
      constructor
      · rintro ⟨j, hj, he⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
      · rintro ⟨j, hj, he⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact ⟨j, hlt, he⟩
        · exact False.elim (Bool.false_ne_true (h.symm.trans he))

theorem distinctCount_eq {Q : Type*} [DecidableEq Q] (q : ℕ → Q) (d : ℕ × ℕ → Bool)
    (hd : ∀ i j, d (i,j) = true ↔ q i = q j) (m : ℕ) :
    distinctCount d m = ((Finset.range m).image q).card := by
  induction m with
  | zero => simp [distinctCount]
  | succ m ih =>
    have h : earlier d m m = true ↔ q m ∈ (Finset.range m).image q := by
      rw [earlier_iff, Finset.mem_image]
      exact ⟨fun ⟨j, hj, he⟩ => ⟨j, Finset.mem_range.mpr hj, ((hd _ _).mp he).symm⟩,
        fun ⟨j, hj, he⟩ => ⟨j, Finset.mem_range.mp hj, (hd _ _).mpr he.symm⟩⟩
    rw [distinctCount, ih, Finset.range_add_one, Finset.image_insert]
    by_cases hm : q m ∈ (Finset.range m).image q
    · rw [h.mpr hm, Finset.insert_eq_of_mem hm]
      rfl
    · rw [Bool.eq_false_iff.mpr (mt h.mp hm), Finset.card_insert_of_notMem hm]
      rfl

theorem distinctCount_initialClasses {G : Type*} [AddCommGroup G] (points : ℕ → G)
    (n : ℕ) (d : ℕ × ℕ → Bool)
    (hd : ∀ i j, d (i,j) = true ↔ ∃ y : G, n • y = points i - points j) (j : ℕ) :
    distinctCount d (j + 1) = initialClasses G points n j := by
  classical
  let q : ℕ → G ⧸ multiples G n := fun i => points i
  have hq (i k : ℕ) : d (i,k) = true ↔ q i = q k :=
    (hd i k).trans (quotient_eq_iff G n _ _).symm
  have hr : Set.range (fun i : Fin (j + 1) => q i.val) =
      ↑((Finset.range (j + 1)).image q) := by
    ext a
    change (∃ i : Fin (j + 1), q i.val = a) ↔ a ∈ (Finset.range (j + 1)).image q
    rw [Finset.mem_image]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.val, Finset.mem_range.mpr i.isLt, hi⟩,
      fun ⟨i, hi, he⟩ => ⟨⟨i, Finset.mem_range.mp hi⟩, he⟩⟩
  change distinctCount d (j + 1) = Nat.card (Set.range fun i : Fin (j + 1) => q i.val)
  rw [distinctCount_eq q d hq, hr, Nat.card_coe_set_eq, Set.ncard_coe_finset]

variable {α : Type} [Primcodable α] {D : α → ℕ × ℕ → Bool}

theorem computable_earlier (hD : Computable₂ D) :
    Computable₂ fun x i => earlier (D x) i i := by
  let step := fun (x : α × ℕ) (y : ℕ × Bool) => cond (D x.1 (x.2,y.1)) true y.2
  have hs : Computable₂ step := Computable.cond
    (hD.comp (Computable.fst.comp .fst)
      ((Computable.snd.comp .fst).pair (Computable.fst.comp .snd)))
    (.const true) (Computable.snd.comp .snd)
  unfold Computable₂
  refine (Computable.nat_rec (f := fun x : α × ℕ => x.2) .snd (.const false) hs).of_eq ?_
  intro x
  unfold step
  generalize x.2 = i
  suffices ∀ m : ℕ,
      Nat.rec (motive := fun _ => Bool) false
        (fun y ih => cond (D x.1 (i,y)) true ih) m = earlier (D x.1) i m from this i
  intro m
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (cond (D x.1 (i,m)) true) ih

theorem computable_distinctCount (hD : Computable₂ D) :
    Computable₂ fun x m => distinctCount (D x) m := by
  let step := fun (x : α × ℕ) (y : ℕ × ℕ) =>
    cond (earlier (D x.1) y.1 y.1) y.2 (y.2 + 1)
  have hs : Computable₂ step := Computable.cond
    ((computable_earlier hD).comp (Computable.fst.comp .fst) (Computable.fst.comp .snd))
    (Computable.snd.comp .snd) (Computable.succ.comp (Computable.snd.comp .snd))
  unfold Computable₂
  refine (Computable.nat_rec (f := fun x : α × ℕ => x.2) .snd (.const 0) hs).of_eq ?_
  intro x
  suffices ∀ m : ℕ,
      Nat.rec (motive := fun _ => ℕ) 0 (fun y ih => step x (y, ih)) m =
        distinctCount (D x.1) m from this x.2
  intro m
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun t => step x (m,t)) ih

/-- The group may vary with the input. Computability is required only of
the divisibility relation on indices, without encoding the abstract point type. -/
theorem computable_initialClasses {G : α → Type*} [∀ x, AddCommGroup (G x)]
    (points : ∀ x, ℕ → G x) (n : ℕ) (hD : Computable₂ D)
    (hd : ∀ x i j, D x (i,j) = true ↔ ∃ y : G x, n • y = points x i - points x j) :
    Computable₂ fun x j => initialClasses (G x) (points x) n j := by
  unfold Computable₂
  exact ((computable_distinctCount hD).comp .fst (Computable.succ.comp .snd)).of_eq
    (fun p => distinctCount_initialClasses (points p.1) n (D p.1) (hd p.1) p.2)

end EffectiveBSD.Kummer
