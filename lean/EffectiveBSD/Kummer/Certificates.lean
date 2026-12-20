/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Kummer.Kummer

/-!
# Certificates from division fibres

A certificate lists one rational point in each of as many distinct classes
as there are elements of the finite Selmer group. Only divisibility of
differences is needed. No Selmer class attached to a point has to be computed.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

open SAV

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (K : Type) [Field K] [NumberField K] [Algebra k K]

theorem separate_iff {n m : ℕ} (hn : 0 < n) (u : Fin m → A.Point K) :
    Separate n u ↔ Function.Injective (fun i => A.pointSel K hn (u i)) := by
  have he (i j : Fin m) : A.pointSel K hn (u i) = A.pointSel K hn (u j) ↔
      ∃ y, n • y = u i - u j := by
    rw [← A.pointSel_eq_zero K hn, map_sub, sub_eq_zero]
  exact ⟨fun h i j hij => h i j ((he i j).mp hij),
    fun h i j hij => h ((he i j).mpr hij)⟩

variable [Module.Finite ℤ (A.Point K)]

/-- Soundness uses only the finite level in the input. In particular, the
modulus need not be prime, and global finiteness of Sha is unnecessary. -/
theorem certificate_sound {n m : ℕ} (hn : 1 < n) (hm : 0 < m)
    (hc : Nat.card (A.Sel K n) = m)
    (u : Fin m → A.Point K) (hu : Separate n u) :
    Nat.log n (m / Nat.card (killed (A.Point K) n)) = Module.finrank ℤ (A.Point K) := by
  have hpos := zero_lt_one.trans hn
  let f := A.pointSel K hpos
  let _ : Finite (A.Sel K n) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hm.ne')
  have hinj := (separate_iff A K hpos u).mp hu
  have hsurj : Function.Surjective f := by
    have hbij := hinj.bijective_of_nat_card_le (by rw [Nat.card_fin, hc])
    intro x
    obtain ⟨i, hi⟩ := hbij.surjective x
    exact ⟨u i, hi⟩
  have hker : f.ker = multiples (A.Point K) n := by
    ext x
    exact A.pointSel_eq_zero K hpos x
  have hidx : m = (multiples (A.Point K) n).index := by
    rw [← hc, ← hker, AddSubgroup.index_ker, f.range_eq_top_of_surjective hsurj,
      AddSubgroup.card_top]
  rw [hidx, index_multiples (A.Point K) hpos,
    Nat.mul_div_cancel _ (card_point_killed_pos A K hpos), Nat.log_pow hn]

variable [Finite (A.Sha K)]

/-- Every sufficiently large prime level has such a finite certificate. -/
theorem certificate_complete {p : ℕ} (hp : p.Prime) (hlarge : Nat.card (A.Sha K) < p) :
    ∃ m : ℕ, 0 < m ∧ Nat.card (A.Sel K p) = m ∧
      ∃ u : Fin m → A.Point K, Separate p u := by
  let _ : Finite (A.Sel K p) := finite_sel A K hp.pos
  have hsurj : Function.Surjective (A.pointSel K hp.pos) := by
    intro x
    apply (A.toSha_eq_zero K hp.pos x).mp
    have hx : A.toSha K p x ∈ killed (A.Sha K) p :=
      (A.mem_range_toSha K hp.pos _).mp ⟨x, rfl⟩
    rw [sha_killed_trivial A K hp hlarge] at hx
    exact hx
  let e := (Nat.equivFinOfCardPos (Nat.card_pos (α := A.Sel K p)).ne').symm
  choose u hu using fun i => hsurj (e i)
  refine ⟨_, Nat.card_pos, rfl, u, (separate_iff A K hp.pos u).mpr ?_⟩
  intro i j hij
  exact e.injective ((hu i).symm.trans (hij.trans (hu j)))

/-- A finite arithmetic witness for the output of the rank algorithm.
The cardinalities and divisibility predicate still require effective realizations. -/
theorem rank_iff_certificate (r : ℕ) :
    Module.finrank ℤ (A.Point K) = r ↔
      ∃ n m : ℕ, 1 < n ∧ 0 < m ∧ Nat.card (A.Sel K n) = m ∧
        Nat.log n (m / Nat.card (killed (A.Point K) n)) = r ∧
        ∃ u : Fin m → A.Point K, Separate n u := by
  constructor
  · intro hr
    obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (Nat.card (A.Sha K) + 1)
    obtain ⟨m, hm, hc, u, hu⟩ := certificate_complete A K hp h
    exact ⟨p, m, hp.one_lt, hm, hc,
      (certificate_sound A K hp.one_lt hm hc u hu).trans hr, u, hu⟩
  · rintro ⟨n, m, hn, hm, hc, hr, u, hu⟩
    exact (certificate_sound A K hn hm hc u hu).symm.trans hr

end EffectiveBSD.Kummer
