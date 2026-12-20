/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.

Arithmetic of the successive Selmer order test. No geometry is assumed in
the definitions below. The arithmetic inputs required by the theorems are
explicit in Models.
-/
import Init

namespace EffectiveBSD.Descent

/-- The strict stopping inequality at a single step. Here t counts
rational p-torsion, c counts classes met, and a,b are successive orders. -/
def accepts (p t c a b : Nat) : Bool :=
  decide (t * b < p * c * a)

theorem accepts_iff {p t c a b : Nat} :
    accepts p t c a b = true ↔ t * b < p * c * a := by
  simp [accepts]

/-- A surplus of even one power of p contradicts acceptance. -/
theorem squeeze {p t c a b r u : Nat}
    (hp : 1 < p) (hc : c ≤ t * p ^ r)
    (hu : r ≤ u) (hb : b = a * p ^ u)
    (h : accepts p t c a b = true) : u = r := by
  have he := accepts_iff.mp h
  rw [hb] at he
  apply Nat.le_antisymm _ hu
  by_cases hs : u ≤ r
  · exact hs
  have hpow := Nat.pow_le_pow_right (Nat.lt_trans (by decide : 0 < 1) hp)
    (show r + 1 ≤ u by omega)
  apply False.elim (Nat.not_le_of_lt he ?_)
  calc
    p * c * a ≤ p * (t * p ^ r) * a :=
      Nat.mul_le_mul_right a (Nat.mul_le_mul_left p hc)
    _ = t * (a * p ^ (r+1)) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ t * (a * p ^ u) := Nat.mul_le_mul_left t (Nat.mul_le_mul_left a hpow)

/-- Once both finite factors have stabilized, a full list suffices. -/
theorem accepts_full {p t a r : Nat} (hp : 1 < p) (ht : 0 < t) (ha : 0 < a) :
    accepts p t (t * p ^ r) a (a * p ^ r) = true := by
  apply accepts_iff.mpr
  have hp' : 0 < p := by omega
  have hpos := Nat.mul_pos ht (Nat.mul_pos ha (Nat.pow_pos (n := r) hp'))
  calc
    _ = 1 * (t * (a * p ^ r)) := (Nat.one_mul _).symm
    _ < p * (t * (a * p ^ r)) := Nat.mul_lt_mul_of_pos_right hp hpos
    _ = _ := by ac_rfl

/-- Executable step for p=2. Values at invalid stages have no specified meaning. -/
def hit (t c a b : Nat) : Option Nat :=
  if accepts 2 t c a b then some ((b / a).log2) else none

theorem hit_sound {t c a b r u k : Nat}
    (ha : 0 < a) (hc : c ≤ t * 2 ^ r)
    (hu : r ≤ u) (hb : b = a * 2 ^ u)
    (h : hit t c a b = some k) : k = r := by
  unfold hit at h
  split at h
  next hacc =>
    have hdiv := Nat.div_eq_of_eq_mul_right ha hb
    rw [hdiv, Nat.log2_two_pow] at h
    exact (Option.some.inj h).symm.trans (squeeze (by decide) hc hu hb hacc)
  next => contradiction

theorem hit_full {t a r : Nat} (ht : 0 < t) (ha : 0 < a) :
    hit t (t * 2 ^ r) a (a * 2 ^ r) = some r := by
  unfold hit
  rw [ite_eq_left (accepts_full (by decide) ht ha)]
  rw [Nat.div_eq_of_eq_mul_right ha rfl, Nat.log2_two_pow]

/-- Input sequences. No field or parameter of this structure encodes a rank. -/
structure Data where
  torsion : Nat
  classes : Nat → Nat
  selmer : Nat → Nat

def Data.stage (d : Data) (i : Nat) : Option Nat :=
  hit d.torsion (d.classes i) (d.selmer i) (d.selmer (i+1))

/-- Cardinal identities and eventual properties needed for the numerical
algorithm. These are hypotheses until supplied for an actual arithmetic input. -/
structure Models (d : Data) (r : Nat) : Prop where
  torsion_pos : 0 < d.torsion
  selmer_pos : ∀ i, 0 < d.selmer i
  bound : ∀ i, d.classes i ≤ d.torsion * 2 ^ r
  growth : ∀ i, ∃ u, r ≤ u ∧ d.selmer (i+1) = d.selmer i * 2 ^ u
  exhaustion : ∃ i, ∀ j, i ≤ j → d.classes j = d.torsion * 2 ^ r
  stable : ∃ i, ∀ j, i ≤ j → d.selmer (j+1) = d.selmer j * 2 ^ r

variable {d : Data} {r : Nat}

theorem Models.sound (m : Models d r) {i k : Nat}
    (h : d.stage i = some k) : k = r := by
  obtain ⟨u, hru, hb⟩ := m.growth i
  exact hit_sound (m.selmer_pos i) (m.bound i) hru hb h

theorem Models.eventually (m : Models d r) :
    ∃ i, ∀ j, i ≤ j → d.stage j = some r := by
  obtain ⟨i, hi⟩ := m.exhaustion
  obtain ⟨l, hl⟩ := m.stable
  refine ⟨max i l, fun j hj => ?_⟩
  unfold Data.stage
  rw [hi j (by omega), hl j (by omega)]
  exact hit_full m.torsion_pos (m.selmer_pos j)

theorem Models.witness (m : Models d r) : ∃ i, (d.stage i).isSome = true := by
  obtain ⟨i, hi⟩ := m.eventually
  exact ⟨i, by rw [hi i (Nat.le_refl i)]; rfl⟩

end EffectiveBSD.Descent
