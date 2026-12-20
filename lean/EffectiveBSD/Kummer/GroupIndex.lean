/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-!
# Counting a quotient of a finitely generated abelian group

The finite summand contributes the size of its multiplication kernel.
The free summand contributes the power of the modulus.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

/-- Distinct members of the list lie in different classes modulo nG. -/
def Separate {G : Type*} [AddCommGroup G] (n : ℕ) {m : ℕ} (u : Fin m → G) : Prop :=
  ∀ i j, (∃ y, n • y = u i - u j) → i = j

variable (G H : Type*) [AddCommGroup G] [AddCommGroup H]

/-- The subgroup killed by n. -/
abbrev killed (n : ℕ) := (nsmulAddMonoidHom (α := G) n).ker

/-- The subgroup of multiples of n. -/
abbrev multiples (n : ℕ) := (nsmulAddMonoidHom (α := G) n).range

theorem multiples_prod (n : ℕ) :
    multiples (G × H) n = (multiples G n).prod (multiples H n) := by
  ext x
  change (∃ y : G × H, n • y = x) ↔ (∃ y : G, n • y = x.1) ∧ (∃ y : H, n • y = x.2)
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1, rfl⟩, ⟨y.2, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a,b), Prod.ext ha hb⟩

theorem index_multiples_of_finite [Finite G] (n : ℕ) :
    (multiples G n).index = Nat.card (killed G n) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := multiples G n))
  rw [AddSubgroup.index_mul_card]
  have h := (killed G n).card_mul_index
  rw [killed, AddSubgroup.index_ker] at h
  exact h.symm

theorem card_killed_torsion {n : ℕ} (hn : 0 < n) :
    Nat.card (killed (Submodule.torsion ℤ G) n) = Nat.card (killed G n) := by
  let f : killed (Submodule.torsion ℤ G) n → killed G n :=
    fun x => ⟨x.val.val, congrArg Subtype.val (show n • x.val = 0 from x.property)⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : killed G n => z.val) h))
  · intro x
    have hx : x.val ∈ Submodule.torsion ℤ G := by
      change x.val ∈ (Submodule.torsion ℤ G).toAddSubgroup
      rw [Submodule.torsion_int]
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, x.property⟩
    exact ⟨⟨⟨x.val, hx⟩, Subtype.ext x.property⟩, rfl⟩

/-- For all positive n, the order of G/nG equals n^rank times the size of G[n]. -/
theorem index_multiples [Module.Finite ℤ G] {n : ℕ} (hn : 0 < n) :
    (multiples G n).index = n ^ Module.finrank ℤ G * Nat.card (killed G n) := by
  let T := Submodule.torsion ℤ G
  let _ : Finite T := Module.finite_of_fg_torsion T (Submodule.torsion_isTorsion (R := ℤ) (M := G))
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _ LinearMap.id T.mkQ_surjective
  let e : G ≃+ T × (G ⧸ T) :=
    (lequivProdOfRightSplitExact T.injective_subtype
      (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hf).symm.toAddEquiv
  have hQ : Module.finrank ℤ (G ⧸ T) = Module.finrank ℤ G :=
    finrank_quotient_eq_of_le_torsion le_rfl
  have hprod : (multiples G n).index = (multiples (T × (G ⧸ T)) n).index := by
    simpa only [multiples, AddEquiv.map_range_nsmulAddMonoidHom] using
      (AddSubgroup.index_map_equiv (multiples G n) e).symm
  rw [hprod, multiples_prod, AddSubgroup.index_prod, index_multiples_of_finite,
    AddSubgroup.index_range_nsmul, hQ, card_killed_torsion G hn, mul_comm]

end EffectiveBSD.Kummer
