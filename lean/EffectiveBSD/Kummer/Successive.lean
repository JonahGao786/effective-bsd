/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Kummer.Primary
public import EffectiveBSD.Kummer.Dyadic

/-!
# Rank and the p-primary part of Sha from consecutive Selmer orders

Level j here compares p^j and p^(j+1). Thus the first test uses j = 0
and the lower order is 1. The points in the certificate need to be
distinguished only modulo p, independently of the level.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

open SAV AddCommGroup

private theorem gap_arith {p T c P M t x t' x' : ℕ}
    (hc : c ≤ P * T) (ht : t ≤ t') (hx : x ≤ x')
    (hstop : T * ((M * P) * t' * x') < p * c * (M * t * x)) :
    t' < p * t ∧ x' < p * x := by
  have bound : t' * x' < p * (t * x) := by
    apply Nat.lt_of_mul_lt_mul_left (a := T * (M * P))
    calc
      _ = T * ((M * P) * t' * x') := by ac_rfl
      _ < p * c * (M * t * x) := hstop
      _ ≤ p * (P * T) * (M * t * x) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
      _ = _ := by ac_rfl
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := x)
    rw [mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) bound
  · apply Nat.lt_of_mul_lt_mul_left (a := t)
    rw [mul_left_comm t p]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ht) bound

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (K : Type) [Field K] [NumberField K] [Algebra k K]

/-- The test includes positivity at the upper level, since Nat.card sends
an infinite type to zero. -/
def Step (p j c : ℕ) : Prop :=
  0 < Nat.card (A.Sel K (p ^ (j + 1))) ∧
  Nat.card (killed (A.Point K) p) * Nat.card (A.Sel K (p ^ (j + 1))) <
    p * c * Nat.card (A.Sel K (p ^ j))

noncomputable def rankFromStep (p j : ℕ) : ℕ :=
  Nat.log p (Nat.card (A.Sel K (p ^ (j + 1))) / Nat.card (A.Sel K (p ^ j)))

noncomputable def primaryFromStep (p j : ℕ) : ℕ :=
  Nat.card (A.Sel K (p ^ (j + 1))) /
    ((p ^ (j + 1)) ^ rankFromStep A K p j * Nat.card (killed (A.Point K) (p ^ (j + 1))))

section

variable [Module.Finite ℤ (A.Point K)]

theorem card_sel_one : Nat.card (A.Sel K 1) = 1 := by
  rw [card_sel A K Nat.one_pos, one_pow, killed_one, killed_one,
    AddSubgroup.card_bot, AddSubgroup.card_bot, one_mul, one_mul]

/-- A successful finite comparison detects both complete primary components
without assuming that Sha, or even its p-primary part, is finite. -/
theorem step_primary {p j c : ℕ} (hp : p.Prime)
    (u : Fin c → A.Point K) (hu : Separate p u) (h : Step A K p j c) :
    (killed (A.Point K) (p ^ j) = primaryComponent (A.Point K) p ∧
      killed (A.Point K) (p ^ (j + 1)) = primaryComponent (A.Point K) p) ∧
    (killed (A.Sha K) (p ^ j) = primaryComponent (A.Sha K) p ∧
      killed (A.Sha K) (p ^ (j + 1)) = primaryComponent (A.Sha K) p) := by
  obtain ⟨hpos, hstop⟩ := h
  have hp' : 0 < p ^ (j + 1) := pow_pos hp.pos _
  rw [card_sel A K hp'] at hpos
  let _ : Finite (killed (A.Sha K) (p ^ (j + 1))) :=
    (Nat.card_pos_iff.mp (Nat.pos_of_mul_pos_left hpos)).2
  let _ : Finite (killed (A.Point K) (p ^ (j + 1))) :=
    (Nat.card_pos_iff.mp (card_point_killed_pos A K hp')).2
  have hpow (r : ℕ) : (p ^ (j + 1)) ^ r = (p ^ j) ^ r * p ^ r := by
    rw [pow_succ, mul_pow]
  rw [card_sel A K hp', card_sel A K (pow_pos hp.pos j), hpow] at hstop
  have ht := AddSubgroup.card_le_of_le (killed_pow_mono (A.Point K) p (Nat.le_succ j))
  have hx := AddSubgroup.card_le_of_le (killed_pow_mono (A.Sha K) p (Nat.le_succ j))
  obtain ⟨ht', hx'⟩ := gap_arith (separate_le A K hp.pos u hu) ht hx hstop
  exact ⟨primary_eq_of_gap _ hp ht', primary_eq_of_gap _ hp hx'⟩

/-- The exact quotient formula for consecutive Selmer orders when the
two primary components have stabilized. -/
theorem card_sel_step {p j : ℕ} (hp : 0 < p)
    (ht : killed (A.Point K) (p ^ j) = killed (A.Point K) (p ^ (j + 1)))
    (hx : killed (A.Sha K) (p ^ j) = killed (A.Sha K) (p ^ (j + 1))) :
    Nat.card (A.Sel K (p ^ (j + 1))) =
      p ^ Module.finrank ℤ (A.Point K) * Nat.card (A.Sel K (p ^ j)) := by
  rw [card_sel A K (pow_pos hp (j+1)), card_sel A K (pow_pos hp j), ht, hx,
    pow_succ' p j, mul_pow]
  ac_rfl

/-- Both numerical outputs are correct as soon as the test passes.
No primary finiteness hypothesis is needed for soundness. -/
theorem step_sound {p j c : ℕ} (hp : p.Prime)
    (u : Fin c → A.Point K) (hu : Separate p u) (h : Step A K p j c) :
    rankFromStep A K p j = Module.finrank ℤ (A.Point K) ∧
      primaryFromStep A K p j = Nat.card (primaryComponent (A.Sha K) p) := by
  obtain ⟨⟨ht, ht'⟩, ⟨hx, hx'⟩⟩ := step_primary A K hp u hu h
  have he := card_sel_step A K hp.pos (ht.trans ht'.symm) (hx.trans hx'.symm)
  have hpos := h.1
  rw [he] at hpos
  have hr : rankFromStep A K p j = Module.finrank ℤ (A.Point K) := by
    rw [rankFromStep, he, Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left hpos),
      Nat.log_pow hp.one_lt]
  refine ⟨hr, ?_⟩
  have hp' : 0 < p ^ (j + 1) := pow_pos hp.pos _
  rw [primaryFromStep, hr, card_sel A K hp', hx',
    Nat.mul_div_cancel_left _ (Nat.mul_pos (pow_pos hp' _) (card_point_killed_pos A K hp'))]

/-- At every sufficiently high level the complete rational quotient
modulo p suffices. It is enough to assume the p-primary part of Sha finite. -/
theorem step_complete {p : ℕ} (hp : p.Prime) [Finite (primaryComponent (A.Sha K) p)] :
    ∃ N : ℕ, ∀ j ≥ N,
      Step A K p j (p ^ Module.finrank ℤ (A.Point K) * Nat.card (killed (A.Point K) p)) := by
  let _ := primary_finite_fg (A.Point K) hp.pos
  obtain ⟨N, ht⟩ := primary_eventually_killed (A.Point K) p
  obtain ⟨M, hx⟩ := primary_eventually_killed (A.Sha K) p
  refine ⟨max N M, fun j hj => ?_⟩
  have hj' := hj.trans (Nat.le_succ j)
  have he := card_sel_step A K hp.pos
    ((ht j ((le_max_left N M).trans hj)).trans (ht (j + 1) ((le_max_left N M).trans hj')).symm)
    ((hx j ((le_max_right N M).trans hj)).trans (hx (j + 1) ((le_max_right N M).trans hj')).symm)
  have hpos : 0 < Nat.card (A.Sel K (p ^ (j + 1))) := by
    have hp' : 0 < p ^ (j + 1) := pow_pos hp.pos _
    rw [card_sel A K hp', hx (j + 1) ((le_max_right N M).trans hj')]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hp' _) (card_point_killed_pos A K hp')) Nat.card_pos
  refine ⟨hpos, ?_⟩
  calc
    _ < p * (Nat.card (killed (A.Point K) p) * Nat.card (A.Sel K (p ^ (j + 1)))) :=
      by simpa only [one_mul] using
        Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.mul_pos (card_point_killed_pos A K hp.pos) hpos)
    _ = _ := by rw [he]; ac_rfl

end

/-- At stage j only indices up to j+1 can be used. The length of a list
of distinct classes is bounded by j+2, so this is a finite test given
the cardinality and division procedures. -/
def StepSeen (points : ℕ → A.Point K) (p j : ℕ) : Prop :=
  ∃ c : Fin (j + 3), Step A K p j c.val ∧
    ∃ u : Fin c.val → Fin (j + 2), Separate p (fun i => points (u i).val)

variable (points : ℕ → A.Point K)

theorem step_seen_complete [Module.Finite ℤ (A.Point K)]
    {p : ℕ} (hp : p.Prime) [Finite (primaryComponent (A.Sha K) p)]
    (hpoints : Function.Surjective points) :
    ∃ N : ℕ, ∀ j ≥ N, StepSeen A K points p j := by
  let c := p ^ Module.finrank ℤ (A.Point K) * Nat.card (killed (A.Point K) p)
  obtain ⟨N, hN⟩ := step_complete A K hp
  obtain ⟨u, hu⟩ := exists_separate A K hp.pos
  choose b hb using fun i => hpoints (u i)
  let t := Finset.univ.sup b
  refine ⟨max N (max c t), fun j hj => ?_⟩
  have hct := (le_max_right N (max c t)).trans hj
  have hc := (le_max_left c t).trans hct
  have hle (i) : b i ≤ j :=
    (Finset.le_sup (f := b) (Finset.mem_univ i)).trans ((le_max_right c t).trans hct)
  refine ⟨⟨c, lt_of_le_of_lt hc (Nat.lt_add_of_pos_right (by decide))⟩,
    hN j ((le_max_left N _).trans hj),
    fun i => ⟨b i, lt_of_le_of_lt (hle i) (Nat.lt_add_of_pos_right (by decide))⟩, ?_⟩
  intro i k hik
  apply hu i k
  rw [← hb i, ← hb k]
  exact hik

/-- Finite certificates for the arithmetic rank and the exact primary order
from the two explicit upstream hypotheses and an exhaustive enumeration. -/
theorem rank_primary_iff_step_of_inputs (mw : MW) (sha : ShaFinite)
    {p : ℕ} (hp : p.Prime) (hpoints : Function.Surjective points) (r q : ℕ) :
    (Module.finrank ℤ (A.Point K) = r ∧ Nat.card (primaryComponent (A.Sha K) p) = q) ↔
      ∃ j : ℕ, StepSeen A K points p j ∧
        rankFromStep A K p j = r ∧ primaryFromStep A K p j = q := by
  let _ := mw.fg A K
  let _ := sha.finite A K
  have sound (j : ℕ) (hs : StepSeen A K points p j) :
      rankFromStep A K p j = Module.finrank ℤ (A.Point K) ∧
      primaryFromStep A K p j = Nat.card (primaryComponent (A.Sha K) p) := by
    obtain ⟨c, h, u, hu⟩ := hs
    exact step_sound A K hp _ hu h
  constructor
  · rintro ⟨rfl, rfl⟩
    obtain ⟨N, hN⟩ := step_seen_complete A K points hp hpoints
    exact ⟨N, hN N le_rfl, sound N (hN N le_rfl)⟩
  · rintro ⟨j, hs, hr, hq⟩
    obtain ⟨hr', hq'⟩ := sound j hs
    exact ⟨hr'.symm.trans hr, hq'.symm.trans hq⟩

end EffectiveBSD.Kummer
