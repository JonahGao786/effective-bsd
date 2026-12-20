/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Kummer.Certificates

/-!
# A fixed tower and strict cardinality certificates

At a large modulus n the factor contributed by Sha is strictly smaller
than n. It need not be trivial. A list of distinct rational classes gives
the lower bound, and an integer comparison supplies the upper bound.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

open SAV

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (K : Type) [Field K] [NumberField K] [Algebra k K]

/-- A proposed rank r passes at level n if it has sufficiently many distinct
classes and the next rank would already require more Selmer classes. -/
def LevelCertificate (n r : ℕ) : Prop :=
  1 < n ∧
  Nat.card (A.Sel K n) < n ^ (r + 1) * Nat.card (killed (A.Point K) n) ∧
  ∃ u : Fin (n ^ r * Nat.card (killed (A.Point K) n)) → A.Point K, Separate n u

section

variable [Module.Finite ℤ (A.Point K)]

theorem card_pointSel_range {n : ℕ} (hn : 0 < n) :
    Nat.card (A.pointSel K hn).range =
      n ^ Module.finrank ℤ (A.Point K) * Nat.card (killed (A.Point K) n) := by
  have hker : (A.pointSel K hn).ker = multiples (A.Point K) n := by
    ext x
    exact A.pointSel_eq_zero K hn x
  rw [← AddSubgroup.index_ker, hker, index_multiples _ hn]

theorem pointSel_range_pos {n : ℕ} (hn : 0 < n) :
    0 < Nat.card (A.pointSel K hn).range := by
  rw [card_pointSel_range A K hn]
  exact Nat.mul_pos (pow_pos hn _) (card_point_killed_pos A K hn)

/-- A separated list cannot contain more points than there are rational classes. -/
theorem separate_le {n m : ℕ} (hn : 0 < n) (u : Fin m → A.Point K) (hu : Separate n u) :
    m ≤ n ^ Module.finrank ℤ (A.Point K) * Nat.card (killed (A.Point K) n) := by
  let f := A.pointSel K hn
  let _ : Finite f.range := (Nat.card_pos_iff.mp (pointSel_range_pos A K hn)).2
  have h : Function.Injective (fun i => f.rangeRestrict (u i)) := by
    intro i j hij
    exact (separate_iff A K hn u).mp hu (congrArg Subtype.val hij)
  rw [← card_pointSel_range A K hn, ← Nat.card_fin m]
  exact Nat.card_le_card_of_injective _ h

/-- The true rank always has a list of the required size. -/
theorem exists_separate {n : ℕ} (hn : 0 < n) :
    ∃ u : Fin (n ^ Module.finrank ℤ (A.Point K) * Nat.card (killed (A.Point K) n)) →
        A.Point K, Separate n u := by
  rw [← card_pointSel_range A K hn]
  let e := (Nat.equivFinOfCardPos (pointSel_range_pos A K hn).ne').symm
  choose u hu using fun i => (e i).property
  refine ⟨u, (separate_iff A K hn u).mpr ?_⟩
  intro i j hij
  exact e.injective (Subtype.ext ((hu i).symm.trans (hij.trans (hu j))))

variable [Finite (A.Sha K)]

/-- A partial list already suffices as soon as the Selmer count is less
than n times the observed count. One need not guess the rank in advance. -/
theorem threshold_sound {n m : ℕ} (hn : 1 < n)
    (u : Fin m → A.Point K) (hu : Separate n u)
    (hstop : Nat.card (A.Sel K n) < n * m) :
    selBound A K n = Module.finrank ℤ (A.Point K) := by
  have hn' := zero_lt_one.trans hn
  have h := lt_of_lt_of_le hstop (Nat.mul_le_mul_left n (separate_le A K hn' u hu))
  rw [card_sel A K hn', mul_comm n (_ * _)] at h
  rw [selBound_eq A K hn']
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact Nat.le_mul_of_pos_right _ Nat.card_pos
  · rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left h) (pow_pos hn' _)

/-- A known bound on the torsion correction suffices in place of its
exact value if one strengthens the stopping inequality. -/
theorem coarse_threshold_sound {n m B : ℕ} (hn : 1 < n)
    (hb : Nat.card (killed (A.Point K) n) ≤ B)
    (u : Fin m → A.Point K) (hu : Separate n u)
    (hstop : Nat.card (A.Sel K n) * B < n * m) :
    Nat.log n (Nat.card (A.Sel K n)) = Module.finrank ℤ (A.Point K) := by
  have hn' := zero_lt_one.trans hn
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [card_sel A K hn']
    exact (Nat.le_mul_of_pos_right _ (card_point_killed_pos A K hn')).trans
      (Nat.le_mul_of_pos_right _ Nat.card_pos)
  · apply Nat.lt_of_mul_lt_mul_right (a := B)
    calc
      _ < n * m := hstop
      _ ≤ n * (n ^ Module.finrank ℤ (A.Point K) * B) :=
        Nat.mul_le_mul_left n ((separate_le A K hn' u hu).trans (Nat.mul_le_mul_left _ hb))
      _ = _ := by rw [pow_succ', mul_assoc]

theorem level_sound {n r : ℕ} (h : LevelCertificate A K n r) :
    Module.finrank ℤ (A.Point K) = r := by
  obtain ⟨hn, hupper, u, hu⟩ := h
  have hn' := zero_lt_one.trans hn
  have ht := card_point_killed_pos A K hn'
  apply le_antisymm
  · have hsize : n ^ Module.finrank ℤ (A.Point K) * Nat.card (killed (A.Point K) n) ≤
        Nat.card (A.Sel K n) := by
      rw [card_sel A K hn']
      exact Nat.le_mul_of_pos_right _ Nat.card_pos
    exact Nat.le_of_not_lt (fun hr => (lt_of_le_of_lt hsize hupper).not_ge
      (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_iff_right hn).mpr hr)))
  · exact (Nat.pow_le_pow_iff_right hn).mp
      (Nat.le_of_mul_le_mul_right (separate_le A K hn' u hu) ht)

theorem level_complete {n : ℕ} (hn : 1 < n) (hlarge : Nat.card (A.Sha K) < n) :
    LevelCertificate A K n (Module.finrank ℤ (A.Point K)) := by
  have hn' := zero_lt_one.trans hn
  refine ⟨hn, ?_, exists_separate A K hn'⟩
  rw [card_sel A K hn', pow_succ, mul_right_comm (n ^ _) n]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.mul_pos (pow_pos hn' _) (card_point_killed_pos A K hn'))
  exact lt_of_le_of_lt
    (Nat.card_le_card_of_injective (fun x : killed (A.Sha K) n => x.val)
      Subtype.val_injective) hlarge

/-- Exactly how many classes the strict comparison needs. -/
theorem threshold_count {n s m : ℕ} (hn : 0 < n) :
    s / n + 1 ≤ m ↔ s < n * m := by
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hn, mul_comm n m]

/-- Every sufficiently large level provides the required number of representatives.
Taking B = 1 gives the version that uses the exact torsion correction in the output.
A uniform torsion bound B gives the version using only the Selmer count. -/
theorem threshold_complete {n B : ℕ} (hn : 0 < n) (hlarge : Nat.card (A.Sha K) * B < n) :
    ∃ u : Fin ((Nat.card (A.Sel K n) * B) / n + 1) → A.Point K, Separate n u := by
  have hsub : Nat.card (killed (A.Sha K) n) ≤ Nat.card (A.Sha K) :=
    Nat.card_le_card_of_injective (fun x : killed (A.Sha K) n => x.val) Subtype.val_injective
  have hle : (Nat.card (A.Sel K n) * B) / n + 1 ≤
      n ^ Module.finrank ℤ (A.Point K) * Nat.card (killed (A.Point K) n) := by
    rw [threshold_count hn, card_sel A K hn, mul_assoc (_ * _) _ B, mul_comm n (_ * _)]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (Nat.mul_le_mul_right B hsub) hlarge)
      (Nat.mul_pos (pow_pos hn _) (card_point_killed_pos A K hn))
  obtain ⟨u, hu⟩ := exists_separate A K hn
  exact ⟨u ∘ Fin.castLE hle,
    fun i j hij => Fin.castLE_injective hle (hu (Fin.castLE hle i) (Fin.castLE hle j) hij)⟩

theorem rank_iff_threshold (r : ℕ) :
    Module.finrank ℤ (A.Point K) = r ↔
      ∃ e : ℕ, let n := 2 ^ (e + 1)
        selBound A K n = r ∧
        ∃ u : Fin (Nat.card (A.Sel K n) / n + 1) → A.Point K, Separate n u := by
  constructor
  · rintro rfl
    let e := Nat.card (A.Sha K)
    have hn : 1 < 2 ^ (e + 1) := Nat.one_lt_pow (Nat.succ_ne_zero _) Nat.one_lt_two
    have he : Nat.card (A.Sha K) < 2 ^ (e + 1) :=
      lt_trans (Nat.lt_succ_self e) (Nat.lt_two_pow_self (n := e + 1))
    refine ⟨e, selBound_eq_rank_large A K hn he, ?_⟩
    have hu := threshold_complete A K (B := 1)
      (zero_lt_one.trans hn) (by simpa only [mul_one] using he)
    rw [mul_one] at hu
    exact hu
  · rintro ⟨e, hr, u, hu⟩
    have hn : 1 < 2 ^ (e + 1) := Nat.one_lt_pow (Nat.succ_ne_zero _) Nat.one_lt_two
    have hstop := (threshold_count (s := Nat.card (A.Sel K (2 ^ (e + 1))))
      (zero_lt_one.trans hn)).mp le_rfl
    exact (threshold_sound A K hn u hu hstop).symm.trans hr

/-- A dyadic certificate with a known uniform torsion bound. The tested
condition and the output do not use the exact torsion counts. -/
theorem rank_iff_coarse_threshold (B : ℕ)
    (hB : ∀ n : ℕ, 1 < n → Nat.card (killed (A.Point K) n) ≤ B) (r : ℕ) :
    Module.finrank ℤ (A.Point K) = r ↔
      ∃ e : ℕ, let n := 2 ^ (e + 1)
        Nat.log n (Nat.card (A.Sel K n)) = r ∧
        ∃ u : Fin (Nat.card (A.Sel K n) * B / n + 1) → A.Point K, Separate n u := by
  constructor
  · rintro rfl
    let e := Nat.card (A.Sha K) * B
    have hn : 1 < 2 ^ (e + 1) := Nat.one_lt_pow (Nat.succ_ne_zero _) Nat.one_lt_two
    have he : Nat.card (A.Sha K) * B < 2 ^ (e + 1) :=
      lt_trans (Nat.lt_succ_self e) (Nat.lt_two_pow_self (n := e + 1))
    obtain ⟨u, hu⟩ := threshold_complete A K (zero_lt_one.trans hn) he
    exact ⟨e, coarse_threshold_sound A K hn (hB _ hn) u hu
      ((threshold_count (zero_lt_one.trans hn)).mp le_rfl), u, hu⟩
  · rintro ⟨e, hr, u, hu⟩
    have hn : 1 < 2 ^ (e + 1) := Nat.one_lt_pow (Nat.succ_ne_zero _) Nat.one_lt_two
    exact (coarse_threshold_sound A K hn (hB _ hn) u hu
      ((threshold_count (zero_lt_one.trans hn)).mp le_rfl)).symm.trans hr

/-- Checking only levels 2, 4, 8, ... suffices, even if Sha has 2-torsion. -/
theorem rank_iff_dyadic (r : ℕ) :
    Module.finrank ℤ (A.Point K) = r ↔
      ∃ e : ℕ, LevelCertificate A K (2 ^ (e + 1)) r := by
  constructor
  · rintro rfl
    let e := Nat.card (A.Sha K)
    exact ⟨e, level_complete A K (Nat.one_lt_pow (Nat.succ_ne_zero e) (by decide))
      (lt_trans (Nat.lt_succ_self e) (Nat.lt_two_pow_self (n := e + 1)))⟩
  · rintro ⟨e, h⟩
    exact level_sound A K h

end

/-- The two explicit inputs have exactly the types supplied by the upstream
Mordell–Weil and finiteness results. This theorem abstracts over those proofs. -/
theorem rank_iff_dyadic_of_inputs (mw : MW) (sha : ShaFinite) (r : ℕ) :
    Module.finrank ℤ (A.Point K) = r ↔
      ∃ e : ℕ, LevelCertificate A K (2 ^ (e + 1)) r := by
  let _ := mw.fg A K
  let _ := sha.finite A K
  exact rank_iff_dyadic A K r

end EffectiveBSD.Kummer
