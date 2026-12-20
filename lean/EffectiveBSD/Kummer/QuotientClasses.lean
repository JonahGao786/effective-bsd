/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Kummer.GroupIndex
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Rational class counts and rank lower bounds

This argument works for every finitely generated abelian group. It can
therefore be applied directly to affine Weierstrass points without any
identification with the points of an abelian scheme.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

variable (G : Type*) [AddCommGroup G]

theorem quotient_eq_iff (n : ℕ) (x y : G) :
    (x : G ⧸ multiples G n) = y ↔ ∃ z : G, n • z = x - y :=
  QuotientAddGroup.eq_iff_sub_mem

theorem separate_iff_quotient (n : ℕ) {m : ℕ} (u : Fin m → G) :
    Separate n u ↔ Function.Injective (fun i => (u i : G ⧸ multiples G n)) :=
  ⟨fun h i j hij => h i j ((quotient_eq_iff G n _ _).mp hij),
    fun h _i _j hij => h ((quotient_eq_iff G n _ _).mpr hij)⟩

/-- Number of different classes among indices zero through j. -/
noncomputable def initialClasses (points : ℕ → G) (n j : ℕ) : ℕ :=
  Nat.card (Set.range fun i : Fin (j + 1) => (points i.val : G ⧸ multiples G n))

variable [Module.Finite ℤ G]

theorem card_killed_fg_pos {n : ℕ} (hn : 0 < n) : 0 < Nat.card (killed G n) := by
  let T := Submodule.torsion ℤ G
  let _ : Finite T := Module.finite_of_fg_torsion T (Submodule.torsion_isTorsion (R := ℤ) (M := G))
  rw [← card_killed_torsion G hn]
  exact Nat.card_pos

theorem quotient_card {n : ℕ} (hn : 0 < n) :
    Nat.card (G ⧸ multiples G n) = n ^ Module.finrank ℤ G * Nat.card (killed G n) := by
  rw [← AddSubgroup.index_eq_card, index_multiples G hn]

theorem quotient_card_pos {n : ℕ} (hn : 0 < n) :
    0 < Nat.card (G ⧸ multiples G n) := by
  rw [quotient_card G hn]
  exact Nat.mul_pos (pow_pos hn _) (card_killed_fg_pos G hn)

/-- A finite lower-bound certificate using only divisibility of differences.
In particular the modulus can always be chosen equal to two. -/
theorem rank_ge_iff_separate {n : ℕ} (hn : 1 < n) (a : ℕ) :
    a ≤ Module.finrank ℤ G ↔
      ∃ u : Fin (n ^ a * Nat.card (killed G n)) → G, Separate n u := by
  have hn' := zero_lt_one.trans hn
  have hpos := quotient_card_pos G hn'
  let _ : Finite (G ⧸ multiples G n) := (Nat.card_pos_iff.mp hpos).2
  constructor
  · intro h
    let e := (Nat.equivFinOfCardPos hpos.ne').symm
    have hle : n ^ a * Nat.card (killed G n) ≤ Nat.card (G ⧸ multiples G n) := by
      rw [quotient_card G hn']
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_iff_right hn).mpr h)
    choose u hu using fun i => QuotientAddGroup.mk_surjective (e (Fin.castLE hle i))
    refine ⟨u, (separate_iff_quotient G n u).mpr ?_⟩
    intro i j hij
    exact Fin.castLE_injective hle (e.injective ((hu i).symm.trans (hij.trans (hu j))))
  · rintro ⟨u, hu⟩
    have h := Nat.card_le_card_of_injective _ ((separate_iff_quotient G n u).mp hu)
    rw [Nat.card_fin, quotient_card G hn'] at h
    exact (Nat.pow_le_pow_iff_right hn).mp
      (Nat.le_of_mul_le_mul_right h (card_killed_fg_pos G hn'))

theorem initialClasses_le (points : ℕ → G) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    initialClasses G points n j ≤ Nat.card (killed G n) * n ^ Module.finrank ℤ G := by
  let _ : Finite (G ⧸ multiples G n) := (Nat.card_pos_iff.mp (quotient_card_pos G hn)).2
  rw [mul_comm, ← quotient_card G hn]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- A surjective enumeration eventually meets every class in the quotient. -/
theorem initialClasses_exhaust (points : ℕ → G) (hpoints : Function.Surjective points)
    {n : ℕ} (hn : 0 < n) :
    ∃ N : ℕ, ∀ j ≥ N,
      initialClasses G points n j = Nat.card (killed G n) * n ^ Module.finrank ℤ G := by
  classical
  let Q := G ⧸ multiples G n
  let _ : Finite Q := (Nat.card_pos_iff.mp (quotient_card_pos G hn)).2
  let _ := Fintype.ofFinite Q
  have surj : Function.Surjective (fun i => (points i : Q)) :=
    QuotientAddGroup.mk_surjective.comp hpoints
  choose b hb using surj
  refine ⟨Finset.univ.sup b, fun j hj => ?_⟩
  have h : Function.Surjective (fun i : Fin (j + 1) => (points i.val : Q)) := by
    intro q
    exact ⟨⟨b q, Nat.lt_succ_of_le ((Finset.le_sup (f := b) (Finset.mem_univ q)).trans hj)⟩,
      hb q⟩
  rw [initialClasses, Set.range_eq_univ.mpr h, mul_comm, ← quotient_card G hn]
  exact Nat.card_congr (Equiv.Set.univ Q)

end EffectiveBSD.Kummer
