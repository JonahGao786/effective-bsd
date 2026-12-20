/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Kummer.QuotientClasses
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# A finite quotient from a finite rank bound

A finite list of separated points generates its own finitely generated
subgroup. Applying the index formula there bounds the length of the list
even when the ambient group is not known to be finitely generated.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

variable (G : Type*) [AddCommGroup G]

theorem separate_le_of_rank_le {r n m : ℕ} (hr : Module.rank ℤ G ≤ (r : Cardinal))
    (hn : 0 < n) [Finite (killed G n)] (u : Fin m → G) (hu : Separate n u) :
    m ≤ n ^ r * Nat.card (killed G n) := by
  let H := Submodule.span ℤ (Set.range u)
  let _ : Module.Finite ℤ H := Module.Finite.span_of_finite ℤ (Set.finite_range u)
  let v : Fin m → H := fun i => ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hv : Separate n v := by
    rintro i j ⟨x, hx⟩
    exact hu i j ⟨x.val, congrArg Subtype.val hx⟩
  have hrH : Module.finrank ℤ H ≤ r := by
    have h := H.rank_le.trans hr
    rw [← Module.finrank_eq_rank] at h
    exact_mod_cast h
  have ht : Nat.card (killed H n) ≤ Nat.card (killed G n) := by
    let f : killed H n → killed G n :=
      fun x => ⟨x.val.val, congrArg Subtype.val (show n • x.val = 0 from x.property)⟩
    exact Nat.card_le_card_of_injective f fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : killed G n => z.val) h))
  let _ : Finite (H ⧸ multiples H n) :=
    (Nat.card_pos_iff.mp (quotient_card_pos H hn)).2
  have h := Nat.card_le_card_of_injective _ ((separate_iff_quotient H n v).mp hv)
  rw [Nat.card_fin, quotient_card H hn] at h
  exact h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hn hrH) ht)

/-- The quotient is finite. Equality in the usual cardinality formula
would in general require stronger hypotheses on the group. -/
theorem finite_quotient_of_rank_le {r n : ℕ} (hr : Module.rank ℤ G ≤ (r : Cardinal))
    (hn : 0 < n) [Finite (killed G n)] : Finite (G ⧸ multiples G n) := by
  by_contra h
  let _ : Infinite (G ⧸ multiples G n) := ⟨h⟩
  let c := n ^ r * Nat.card (killed G n)
  let e : Fin (c + 1) ↪ G ⧸ multiples G n :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  choose u hu using fun i => QuotientAddGroup.mk_surjective (e i)
  have sep : Separate n u := by
    apply (separate_iff_quotient G n u).mpr
    intro i j hij
    exact e.injective ((hu i).symm.trans (hij.trans (hu j)))
  exact Nat.not_succ_le_self c (separate_le_of_rank_le G hr hn u sep)

end EffectiveBSD.Kummer
