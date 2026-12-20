/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Kummer.GroupIndex
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Detecting the full primary component at two successive levels

If the kernel of multiplication by p^(j+1) grows by a factor smaller than p,
there has been no growth, and every p-primary element is already killed by p^j.
Only the upper kernel needs to be finite for this implication.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

open AddCommGroup

variable (G : Type*) [AddCommGroup G]

theorem killed_one : killed G 1 = ⊥ := by
  ext x
  change (1 : ℕ) • x = 0 ↔ x = 0
  rw [one_nsmul]

theorem killed_pow_mono (p : ℕ) : Monotone (fun i : ℕ => killed G (p ^ i)) := by
  intro i j hij x hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  change p ^ (i + k) • x = 0
  rw [pow_add, mul_comm, mul_smul, show p ^ i • x = 0 from hx, smul_zero]

theorem killed_le_primary (p j : ℕ) : killed G (p ^ j) ≤ primaryComponent G p :=
  fun _ hx => ⟨j, hx⟩

theorem primary_finite_fg [Module.Finite ℤ G] {p : ℕ} (hp : 0 < p) :
    Finite (primaryComponent G p) := by
  let T := Submodule.torsion ℤ G
  let _ : Finite T := Module.finite_of_fg_torsion T (Submodule.torsion_isTorsion (R := ℤ) (M := G))
  have h : primaryComponent G p ≤ T.toAddSubgroup := by
    change primaryComponent G p ≤ (Submodule.torsion ℤ G).toAddSubgroup
    rw [Submodule.torsion_int]
    rintro x ⟨j, hj⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ j, pow_pos hp _, hj⟩
  exact Finite.of_injective _ (AddSubgroup.inclusion_injective h)

/-- A finite primary component is attained at every sufficiently high level. -/
theorem primary_eventually_killed (p : ℕ) [Finite (primaryComponent G p)] :
    ∃ N : ℕ, ∀ j ≥ N, killed G (p ^ j) = primaryComponent G p := by
  classical
  let _ := Fintype.ofFinite (primaryComponent G p)
  choose k hk using fun x : primaryComponent G p => mem_primaryComponent.mp x.property
  refine ⟨Finset.univ.sup k, fun j hj => le_antisymm (killed_le_primary G p j) ?_⟩
  intro x hx
  let y : primaryComponent G p := ⟨x, hx⟩
  have h : k y ≤ j := (Finset.le_sup (f := k) (Finset.mem_univ y)).trans hj
  exact killed_pow_mono G p h (show x ∈ killed G (p ^ k y) from hk y)

/-- Stabilization of successive kernels implies permanent stabilization.
This step does not require finiteness or primality. -/
theorem primary_eq_of_plateau {p j : ℕ} (h : killed G (p ^ j) = killed G (p ^ (j + 1))) :
    killed G (p ^ j) = primaryComponent G p := by
  refine le_antisymm (killed_le_primary G p j) ?_
  rintro x ⟨i, hx⟩
  induction i generalizing x with
  | zero =>
    rw [pow_zero, one_nsmul] at hx
    exact hx.symm ▸ (killed G (p ^ j)).zero_mem
  | succ i ih =>
    rw [pow_succ, mul_smul] at hx
    have hy : p ^ j • (p • x) = 0 := ih hx
    apply h.ge
    change p ^ (j + 1) • x = 0
    rw [pow_succ, mul_smul, hy]

theorem card_killed_prime_power {p : ℕ} (hp : p.Prime) (j : ℕ)
    [Finite (killed G (p ^ j))] :
    ∃ a : ℕ, Nat.card (killed G (p ^ j)) = p ^ a := by
  let _ : Fact p.Prime := ⟨hp⟩
  let H := killed G (p ^ j)
  have hg : IsPGroup p (Multiplicative H) := by
    intro x
    refine ⟨j, ?_⟩
    change p ^ j • (Multiplicative.toAdd x) = (0 : H)
    exact Subtype.ext (Multiplicative.toAdd x).property
  exact (IsPGroup.iff_card (p := p) (G := Multiplicative H)).mp hg

theorem killed_growth {p : ℕ} (hp : p.Prime) (j : ℕ)
    [Finite (killed G (p ^ (j + 1)))] :
    ∃ e : ℕ, Nat.card (killed G (p ^ (j + 1))) = Nat.card (killed G (p ^ j)) * p ^ e := by
  have hle : killed G (p ^ j) ≤ killed G (p ^ (j + 1)) :=
    killed_pow_mono G p (Nat.le_succ j)
  let _ : Finite (killed G (p ^ j)) := Finite.of_injective _ (AddSubgroup.inclusion_injective hle)
  obtain ⟨a, ha⟩ := card_killed_prime_power G hp j
  obtain ⟨b, hb⟩ := card_killed_prime_power G hp (j + 1)
  have hc := AddSubgroup.card_le_of_le hle
  rw [ha, hb] at hc
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.pow_le_pow_iff_right hp.one_lt).mp hc)
  exact ⟨e, by rw [ha, hb, pow_add]⟩

theorem primary_eq_of_gap {p j : ℕ} (hp : p.Prime)
    [Finite (killed G (p ^ (j + 1)))]
    (h : Nat.card (killed G (p ^ (j + 1))) < p * Nat.card (killed G (p ^ j))) :
    killed G (p ^ j) = primaryComponent G p ∧
      killed G (p ^ (j + 1)) = primaryComponent G p := by
  have hle : killed G (p ^ j) ≤ killed G (p ^ (j + 1)) :=
    killed_pow_mono G p (Nat.le_succ j)
  let _ : Finite (killed G (p ^ j)) := Finite.of_injective _ (AddSubgroup.inclusion_injective hle)
  obtain ⟨a, ha⟩ := card_killed_prime_power G hp j
  obtain ⟨b, hb⟩ := card_killed_prime_power G hp (j + 1)
  have heq : killed G (p ^ j) = killed G (p ^ (j + 1)) := by
    apply AddSubgroup.eq_of_le_of_card_ge hle
    rw [hb, ha, ← pow_succ'] at h
    rw [ha, hb]
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mpr
      (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.one_lt).mp h))
  have hfull := primary_eq_of_plateau G heq
  exact ⟨hfull, heq.symm.trans hfull⟩

end EffectiveBSD.Kummer
