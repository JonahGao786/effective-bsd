/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Kummer.GroupIndex
public import OAI.NumberTheory.ShaAV.Selmer.Finite
public import OAI.NumberTheory.ShaAV.Pow.Points
public import OAI.NumberTheory.ShaAV.Descent.Interfaces
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Finite-level Selmer cardinalities and arithmetic rank

The group maps used here are the finite-level maps of the pinned Family 386
sources. No computational content is ascribed to Nat.card. For an effective
application one must compute the three finite cardinalities being compared.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

open SAV

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (K : Type) [Field K] [NumberField K] [Algebra k K]

/-- The order identity from exactness. Nat.card is zero on infinite types. -/
theorem card_sel_exact {n : ℕ} (hn : 0 < n) :
    Nat.card (A.Sel K n) =
      (multiples (A.Point K) n).index * Nat.card (killed (A.Sha K) n) := by
  let f := A.pointSel K hn
  let g := A.toSha K n
  have hker : f.ker = multiples (A.Point K) n := by
    ext x
    exact A.pointSel_eq_zero K hn x
  have hexact : g.ker = f.range := by
    ext x
    exact A.toSha_eq_zero K hn x
  have hrange : g.range = killed (A.Sha K) n := by
    ext x
    exact A.mem_range_toSha K hn x
  calc
    _ = Nat.card g.ker * g.ker.index := g.ker.card_mul_index.symm
    _ = Nat.card f.range * Nat.card g.range := by rw [AddSubgroup.index_ker, hexact]
    _ = _ := by rw [← AddSubgroup.index_ker f, hker, hrange]

omit [NumberField K] in
/-- Multiplication fibres over the base field have finite kernels. -/
theorem card_point_killed_pos {n : ℕ} (hn : 0 < n) :
    0 < Nat.card (killed (A.Point K) n) := by
  let _ : Finite (killed (A.Point K) n) :=
    Set.finite_coe_iff.mpr (PowAPI.finite A K hn)
  exact Nat.card_pos

variable [Module.Finite ℤ (A.Point K)]

/-- The two finite factors give the torsion and Tate–Shafarevich corrections. -/
theorem card_sel {n : ℕ} (hn : 0 < n) :
    Nat.card (A.Sel K n) = n ^ Module.finrank ℤ (A.Point K) *
      Nat.card (killed (A.Point K) n) * Nat.card (killed (A.Sha K) n) := by
  rw [card_sel_exact A K hn, index_multiples (A.Point K) hn]

/-- Torsion-corrected Selmer size, expressed as an integer logarithm to base p. -/
noncomputable def selBound (p : ℕ) : ℕ :=
  Nat.log p (Nat.card (A.Sel K p) / Nat.card (killed (A.Point K) p))

theorem selBound_eq {p : ℕ} (hp : 0 < p) :
    selBound A K p =
      Nat.log p (p ^ Module.finrank ℤ (A.Point K) * Nat.card (killed (A.Sha K) p)) := by
  rw [selBound, card_sel A K hp, mul_right_comm,
    Nat.mul_div_cancel _ (card_point_killed_pos A K hp)]

variable [Finite (A.Sha K)]

/-- Under both finiteness hypotheses the Selmer group really is finite. -/
theorem finite_sel {n : ℕ} (hn : 0 < n) : Finite (A.Sel K n) := by
  have h : 0 < Nat.card (A.Sel K n) := by
    rw [card_sel A K hn]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hn _) (card_point_killed_pos A K hn)) Nat.card_pos
  exact (Nat.card_pos_iff.mp h).2

theorem rank_le_selBound {p : ℕ} (hp : 1 < p) :
    Module.finrank ℤ (A.Point K) ≤ selBound A K p := by
  rw [selBound_eq A K (zero_lt_one.trans hp)]
  exact Nat.le_log_of_pow_le hp (Nat.le_mul_of_pos_right _ Nat.card_pos)

/-- Even a fixed prime-power tower suffices. The size of the Sha correction
is bounded independently of n, and so disappears under the integer logarithm
for every sufficiently large n. -/
theorem selBound_eq_rank_large {n : ℕ} (hn : 1 < n) (hlarge : Nat.card (A.Sha K) < n) :
    selBound A K n = Module.finrank ℤ (A.Point K) := by
  rw [selBound_eq A K (zero_lt_one.trans hn)]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact Nat.le_mul_of_pos_right _ Nat.card_pos
  · rw [pow_succ]
    apply Nat.mul_lt_mul_of_pos_left _ (pow_pos (zero_lt_one.trans hn) _)
    exact lt_of_le_of_lt
      (Nat.card_le_card_of_injective (fun x : killed (A.Sha K) n => x.val)
        Subtype.val_injective) hlarge

omit [NumberField k] [Module.Finite ℤ (A.Point K)] in
theorem sha_killed_trivial {p : ℕ} (hp : p.Prime) (hlarge : Nat.card (A.Sha K) < p) :
    killed (A.Sha K) p = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr ?_
  intro x hx
  have hd : addOrderOf x ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h
  · exact False.elim (hlarge.not_ge (h ▸ addOrderOf_le_card (x := x)))

/-- Every prime larger than the order of Sha gives equality. -/
theorem selBound_eq_rank {p : ℕ} (hp : p.Prime) (hlarge : Nat.card (A.Sha K) < p) :
    selBound A K p = Module.finrank ℤ (A.Point K) := by
  rw [selBound_eq A K hp.pos, sha_killed_trivial A K hp hlarge,
    AddSubgroup.card_bot, mul_one, Nat.log_pow hp.one_lt]

/-- No numerical bound on the exceptional primes needs to be available. -/
theorem rank_isLeast :
    IsLeast {r : ℕ | ∃ p : ℕ, p.Prime ∧ selBound A K p = r}
      (Module.finrank ℤ (A.Point K)) := by
  constructor
  · obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (Nat.card (A.Sha K) + 1)
    exact ⟨p, hp, selBound_eq_rank A K hp h⟩
  · rintro r ⟨p, hp, rfl⟩
    exact rank_le_selBound A K hp.one_lt

/-- The minimum formula can use only powers of two. -/
theorem rank_isLeast_dyadic :
    IsLeast {r : ℕ | ∃ e : ℕ, selBound A K (2 ^ (e + 1)) = r}
      (Module.finrank ℤ (A.Point K)) := by
  constructor
  · let e := Nat.card (A.Sha K)
    exact ⟨e, selBound_eq_rank_large A K (Nat.one_lt_pow (Nat.succ_ne_zero e) (by decide))
      (lt_trans (Nat.lt_succ_self e) (Nat.lt_two_pow_self (n := e + 1)))⟩
  · rintro r ⟨e, rfl⟩
    exact rank_le_selBound A K (Nat.one_lt_pow (Nat.succ_ne_zero e) (by decide))

end EffectiveBSD.Kummer
