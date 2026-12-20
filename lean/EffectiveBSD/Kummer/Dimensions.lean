/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Kummer.Kummer
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness

/-!
# The prime-level formula in vector-space dimensions

For a prime p, any additive abelian group killed by p has its canonical
vector-space structure over the field ZMod p. We use this structure on the
three groups in the Kummer order formula.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

open SAV

noncomputable def dimensionFp (p : ℕ) (M : Type*) [AddCommGroup M] (h : ∀ x : M, p • x = 0) : ℕ :=
  letI := AddCommGroup.zmodModule h
  Module.finrank (ZMod p) M

theorem card_dimensionFp {p : ℕ} (hp : p.Prime) (M : Type*) [AddCommGroup M] [Finite M]
    (h : ∀ x : M, p • x = 0) : Nat.card M = p ^ dimensionFp p M h := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := AddCommGroup.zmodModule h
  let _ := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  rfl

noncomputable def killedDimension (G : Type*) [AddCommGroup G] (p : ℕ) : ℕ :=
  dimensionFp p (killed G p) (fun x => Subtype.ext x.property)

theorem card_killedDimension {p : ℕ} (hp : p.Prime) (G : Type*) [AddCommGroup G]
    [Finite (killed G p)] : Nat.card (killed G p) = p ^ killedDimension G p :=
  card_dimensionFp hp (killed G p) _

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (K : Type) [Field K] [NumberField K] [Algebra k K]

noncomputable def selDimension (p : ℕ) : ℕ :=
  dimensionFp p (A.Sel K p) (A.smul_sel K p)

variable [Module.Finite ℤ (A.Point K)] [Finite (A.Sha K)]

/-- Actual vector-space dimensions for all three finite levels. -/
theorem prime_dimension {p : ℕ} (hp : p.Prime) :
    selDimension A K p = Module.finrank ℤ (A.Point K) +
      killedDimension (A.Point K) p + killedDimension (A.Sha K) p := by
  let _ : Finite (killed (A.Point K) p) :=
    (Nat.card_pos_iff.mp (card_point_killed_pos A K hp.pos)).2
  let _ : Finite (A.Sel K p) := finite_sel A K hp.pos
  apply Nat.pow_right_injective hp.one_lt
  dsimp only
  rw [selDimension, ← card_dimensionFp hp, pow_add, pow_add,
    ← card_killedDimension hp, ← card_killedDimension hp]
  exact card_sel A K hp.pos

theorem selBound_eq_dimension {p : ℕ} (hp : p.Prime) :
    selBound A K p = selDimension A K p - killedDimension (A.Point K) p := by
  rw [prime_dimension A K hp, Nat.add_right_comm, Nat.add_sub_cancel,
    selBound_eq A K hp.pos, card_killedDimension hp, ← pow_add, Nat.log_pow hp.one_lt]

/-- All primes outside the finite support of Sha give the exact rank. -/
theorem dimension_eq_rank_of_not_dvd {p : ℕ} (hp : p.Prime)
    (hgood : ¬ p ∣ Nat.card (A.Sha K)) :
    selDimension A K p - killedDimension (A.Point K) p = Module.finrank ℤ (A.Point K) := by
  have hz : killed (A.Sha K) p = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).mpr ?_
    intro x hx
    have hd : addOrderOf x ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
    rcases (Nat.dvd_prime hp).mp hd with he | he
    · exact AddMonoid.addOrderOf_eq_one_iff.mp he
    · exact False.elim (hgood (he ▸ addOrderOf_dvd_natCard x))
  rw [← selBound_eq_dimension A K hp, selBound_eq A K hp.pos, hz,
    AddSubgroup.card_bot, mul_one, Nat.log_pow hp.one_lt]

/-- The minimum of the Selmer dimension minus the rational torsion dimension. -/
theorem rank_isLeast_dimensions :
    IsLeast {a : ℕ | ∃ p : ℕ, p.Prime ∧
        selDimension A K p - killedDimension (A.Point K) p = a}
      (Module.finrank ℤ (A.Point K)) := by
  obtain ⟨⟨p, hp, h⟩, hmin⟩ := rank_isLeast A K
  constructor
  · exact ⟨p, hp, (selBound_eq_dimension A K hp).symm.trans h⟩
  · rintro a ⟨q, hq, ha⟩
    exact hmin ⟨q, hq, (selBound_eq_dimension A K hq).trans ha⟩

end EffectiveBSD.Kummer
