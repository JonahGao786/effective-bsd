/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Search
import EffectiveBSD.Triangles
import Mathlib.Data.Rat.Lemmas

/-!
# Positive semidecision by rational triangles

A certificate (a,b,c,d) records the rational sides a/d, b/d, c/d.
-/

namespace EffectiveBSD

def TriangleWitness (n a b c d : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    a * a + b * b = c * c ∧ a * b = 2 * n * (d * d)

instance (n a b c d : ℕ) : Decidable (TriangleWitness n a b c d) := by
  unfold TriangleWitness
  infer_instance

private theorem clear_pos (q : ℚ) (hq : 0 < q) :
    ∃ a d : ℕ, 0 < d ∧ (a : ℚ) = q * d := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨q.num.toNat, q.den, Nat.pos_of_ne_zero q.den_ne_zero, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.le)]
  exact (div_eq_iff hd).mp q.num_div_den

theorem congruent_iff_witness (n : ℕ) :
    CongruentNumber n ↔ ∃ a b c d, TriangleWitness n a b c d := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, ht, he⟩
    obtain ⟨u, d, hd, hu⟩ := clear_pos x hx
    obtain ⟨v, e, hep, hv⟩ := clear_pos y hy
    obtain ⟨w, f, hf, hw⟩ := clear_pos z hz
    let D := d * e * f
    let a := u * e * f
    let b := v * d * f
    let c := w * d * e
    have hD : 0 < D := Nat.mul_pos (Nat.mul_pos hd hep) hf
    have ha : (a : ℚ) = x * D := by
      dsimp [a, D]
      push_cast
      rw [hu]
      ring
    have hb : (b : ℚ) = y * D := by
      dsimp [b, D]
      push_cast
      rw [hv]
      ring
    have hc : (c : ℚ) = z * D := by
      dsimp [c, D]
      push_cast
      rw [hw]
      ring
    have hD' : 0 < (D : ℚ) := by exact_mod_cast hD
    refine ⟨a, b, c, D, ?_, ?_, ?_, hD, ?_, ?_⟩
    · exact_mod_cast (show 0 < (a : ℚ) by rw [ha]; exact mul_pos hx hD')
    · exact_mod_cast (show 0 < (b : ℚ) by rw [hb]; exact mul_pos hy hD')
    · exact_mod_cast (show 0 < (c : ℚ) by rw [hc]; exact mul_pos hz hD')
    · have h : (a : ℚ) * a + b * b = c * c := by
        rw [ha, hb, hc, ← sq, ← sq, ← sq, mul_pow, mul_pow, mul_pow, ← add_mul, ht]
      exact_mod_cast h
    · have h : (a : ℚ) * b = 2 * (n : ℚ) * (D * D) := by
        rw [ha, hb, mul_mul_mul_comm, he]
      exact_mod_cast h
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, ht, he⟩
    have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
    have ht' : (a : ℚ) * a + b * b = c * c := by exact_mod_cast ht
    have he' : (a : ℚ) * b = 2 * (n : ℚ) * (d * d) := by exact_mod_cast he
    refine ⟨a / (d : ℚ), b / (d : ℚ), c / (d : ℚ), ?_, ?_, ?_, ?_, ?_⟩
    · exact div_pos (by exact_mod_cast ha) hd'
    · exact div_pos (by exact_mod_cast hb) hd'
    · exact div_pos (by exact_mod_cast hc) hd'
    · rw [div_pow, div_pow, div_pow, ← add_div, sq, sq (b : ℚ), sq (c : ℚ), ht']
    · rw [div_mul_div_comm, he', mul_div_cancel_right₀ _ (mul_pos hd' hd').ne']

/-- A single natural number codes four natural numbers. -/
def checkTriangle (n k : ℕ) : Bool :=
  decide (TriangleWitness n k.unpair.1.unpair.1 k.unpair.1.unpair.2
    k.unpair.2.unpair.1 k.unpair.2.unpair.2)

theorem checkTriangle_iff (n : ℕ) : (∃ k, checkTriangle n k = true) ↔ CongruentNumber n := by
  rw [congruent_iff_witness]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, _, _, _, of_decide_eq_true hk⟩
  · rintro ⟨a, b, c, d, h⟩
    refine ⟨Nat.pair (Nat.pair a b) (Nat.pair c d), ?_⟩
    simpa [checkTriangle, Nat.unpair_pair]

theorem primrec_checkTriangle : Primrec₂ checkTriangle := by
  have hw : Primrec (fun x : ℕ × ℕ => x.2.unpair) := Primrec.unpair.comp .snd
  have hl := Primrec.unpair.comp (Primrec.fst.comp hw)
  have hr := Primrec.unpair.comp (Primrec.snd.comp hw)
  have a := Primrec.fst.comp hl
  have b := Primrec.snd.comp hl
  have c := Primrec.fst.comp hr
  have d := Primrec.snd.comp hr
  have ht := Primrec.eq.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp a a) (Primrec.nat_mul.comp b b))
    (Primrec.nat_mul.comp c c)
  have he := Primrec.eq.comp (Primrec.nat_mul.comp a b)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) .fst) (Primrec.nat_mul.comp d d))
  exact ((Primrec.nat_lt.comp (.const 0) a).and
    ((Primrec.nat_lt.comp (.const 0) b).and
    ((Primrec.nat_lt.comp (.const 0) c).and
    ((Primrec.nat_lt.comp (.const 0) d).and (ht.and he))))).decide

theorem re_congruent : REPred CongruentNumber := by
  have hp : Partrec (fun n => Nat.rfind (fun k => Part.some (checkTriangle n k))) :=
    Partrec.rfind primrec_checkTriangle.to_comp.partrec
  refine hp.dom_re.of_eq fun n => ?_
  rw [← checkTriangle_iff]
  constructor
  · intro h
    obtain ⟨k, hk, _⟩ := Nat.rfind_dom.mp h
    exact ⟨k, (Part.mem_some_iff.mp hk).symm⟩
  · rintro ⟨k, hk⟩
    exact Nat.rfind_dom.mpr ⟨k, Part.mem_some_iff.mpr hk.symm, fun {_} _ => trivial⟩

/-- Search without a representation formula. A negative test must supply
positive evidence, such as exclusion of zero by a proved enclosure. -/
structure ExcludesTriangle (negative : ℕ → ℕ → Bool) : Prop where
  sound : ∀ n i, negative n i = true → ¬ CongruentNumber n
  complete : ∀ n, ¬ CongruentNumber n → ∃ i, negative n i = true

def raceStep (negative : ℕ → ℕ → Bool) (n i : ℕ) : Option Bool :=
  if checkTriangle n i then some true
  else if negative n i then some false else none

theorem race_correct {neg : ℕ → ℕ → Bool} (h : ExcludesTriangle neg)
    (n i : ℕ) (b : Bool) (hit : raceStep neg n i = some b) :
    b = true ↔ CongruentNumber n := by
  unfold raceStep at hit
  split at hit
  next hpos =>
    have hg := (checkTriangle_iff n).mp ⟨i, hpos⟩
    simp [← Option.some.inj hit, hg]
  next =>
    split at hit
    next hn =>
      have hg := h.sound n i hn
      simp [← Option.some.inj hit, hg]
    next => contradiction

theorem race_terminates {neg : ℕ → ℕ → Bool} (h : ExcludesTriangle neg) (n : ℕ) :
    ∃ i, (raceStep neg n i).isSome = true := by
  by_cases hn : CongruentNumber n
  · obtain ⟨k, hk⟩ := (checkTriangle_iff n).mpr hn
    exact ⟨k, by simp [raceStep, hk]⟩
  · obtain ⟨k, hk⟩ := h.complete n hn
    exact ⟨k, by simp [raceStep, hk]; split <;> rfl⟩

def race {neg : ℕ → ℕ → Bool} (h : ExcludesTriangle neg) (n : ℕ) : Bool :=
  first (raceStep neg n) (race_terminates h n)

theorem race_iff {neg : ℕ → ℕ → Bool} (h : ExcludesTriangle neg) (n : ℕ) :
    race h n = true ↔ CongruentNumber n :=
  race_correct h n _ _ (first_spec _ (race_terminates h n))

theorem computable_race {neg : ℕ → ℕ → Bool} (h : ExcludesTriangle neg)
    (hneg : Computable₂ neg) : Computable (race h) := by
  have hc : Computable₂ (raceStep neg) := by
    refine (Computable.cond primrec_checkTriangle.to_comp (.const (some true))
      (Computable.cond hneg (.const (some false)) (.const none))).of_eq ?_
    intro x
    simp only [raceStep]
    cases checkTriangle x.1 x.2 <;> cases neg x.1 x.2 <;> rfl
  apply computable_of_stages hc
  · intro n i b hb
    exact Bool.eq_iff_iff.mpr ((race_correct h n i b hb).trans (race_iff h n).symm)
  · intro n
    exact ⟨_, _, first_spec _ (race_terminates h n)⟩

theorem computable_congruent_of_negative {neg : ℕ → ℕ → Bool} (h : ExcludesTriangle neg)
    (hneg : Computable₂ neg) : ComputablePred CongruentNumber :=
  ComputablePred.computable_iff.mpr ⟨race h, computable_race h hneg,
    funext fun n => propext (race_iff h n).symm⟩

end EffectiveBSD
