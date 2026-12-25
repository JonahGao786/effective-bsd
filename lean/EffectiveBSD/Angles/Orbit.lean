/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
An elementary rational torsion argument for the four specified twists.
A minimum two-adic valuation in a finite orbit of regular points is
incompatible with two further doublings.
-/
import EffectiveBSD.Angles.Doubling
import Mathlib.Data.Set.Finite.Lemmas

namespace EffectiveBSD.Angles

open WeierstrassCurve
local notation "V" => padicValRat 2

variable {a b n : ℕ}

noncomputable def orbitVal : (E a b n).toAffine.Point → ℤ
  | .zero => 0
  | .some x _ _ => V (x/n)

theorem advance (h : Four a b) (hn : 0 < n) (P : (E a b n).toAffine.Point)
    (hp : (2:ℕ) • P ≠ 0) :
    (2:ℕ) • (P+P) ≠ 0 ∧
      (orbitVal (P+P) < 0 ∨ (orbitVal P = 2 ∧ orbitVal (P+P) = 3)) ∧
      (orbitVal P < 0 → orbitVal (P+P) = orbitVal P - 2) := by
  match P, hp with
  | .zero,hp => exact (hp (by rw [two_nsmul]; rfl)).elim
  | .some x y hxy,hp =>
    have hy := (twice_ne_iff hxy).mp hp
    have hx := (normalized_regular hn hxy).mp hy
    obtain ⟨x',y',hxy',hd,ht⟩ := normalized_double hn hxy hy
    rw [hd]
    simp only [twice_ne_iff, normalized_regular hn hxy', orbitVal, ht]
    exact ⟨dup_regular h hx, v_dup_cases h hx, v_dup_neg h hx⟩

theorem no_extra (h : Four a b) (hn : 0 < n) : ¬ Extra (E a b n) := by
  rintro ⟨P,hp,hfin⟩
  let S := {Q : (E a b n).toAffine.Point |
    Q ∈ AddSubmonoid.multiples P ∧ (2:ℕ) • Q ≠ 0}
  have hfinite : S.Finite :=
    (finite_multiples.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr hfin)).subset
      (fun _ hQ => hQ.1)
  have hmem : P ∈ S := ⟨AddSubmonoid.mem_multiples_iff _ _ |>.mpr
    ⟨1,one_smul _ _⟩,hp⟩
  obtain ⟨Q,hQ,hmin⟩ := Set.exists_min_image S orbitVal hfinite ⟨P,hmem⟩
  have h1 := advance h hn Q hQ.2
  have hQ' : Q+Q ∈ S := ⟨(AddSubmonoid.multiples P).add_mem hQ.1 hQ.1,h1.1⟩
  have h2 := advance h hn (Q+Q) hQ'.2
  have hQ'' : (Q+Q)+(Q+Q) ∈ S := ⟨(AddSubmonoid.multiples P).add_mem hQ'.1 hQ'.1,h2.1⟩
  have hm := hmin _ hQ'
  have hm' := hmin _ hQ''
  have hc := h1.2.1
  have hd := h1.2.2
  have he := h2.2.1
  omega

theorem torsion_iff_twice_eq_zero (h : Four a b) (hn : 0 < n)
    (P : (E a b n).toAffine.Point) :
    IsOfFinAddOrder P ↔ (2:ℕ) • P = 0 := by
  constructor
  · intro hp
    by_contra hne
    exact no_extra h hn ⟨P,hne,isOfFinAddOrder_iff_nsmul_eq_zero.mp hp⟩
  · intro hp
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,hp⟩

theorem four_rank (h : Four a b) (hn : 0 < n) :
    Congruent a b n ↔ Module.rank ℤ (E a b n).toAffine.Point ≠ 0 := by
  rw [congruent_iff_rank_or_extra h.positive.1 h.positive.2 hn,
    or_iff_left (no_extra h hn)]

end EffectiveBSD.Angles
