/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Search
import EffectiveBSD.Kummer.Central
import EffectiveBSD.Kummer.ClassAlgorithm

/-!
# Computability of the analytic certificate search

A stage codes a derivative order, a test index for nonvanishing and a
prefix length in the point enumeration. The nonvanishing tests may have
false negatives at early stages. They must never have false positives.
-/

namespace EffectiveBSD.Kummer

open OAI.NumberTheory

/-- Input tuple of a nonvanishing flag, rational two-torsion order,
proposed rank, and number of represented classes modulo two. -/
def analyticAccept (z : Bool × ℕ × ℕ × ℕ) : Option ℕ :=
  cond z.1 (if z.2.1 * 2 ^ z.2.2.1 ≤ z.2.2.2 then some z.2.2.1 else none) none

theorem analyticAccept_iff {v : Bool} {t a c r : ℕ} :
    analyticAccept (v,t,a,c) = some r ↔ v = true ∧ t * 2 ^ a ≤ c ∧ a = r := by
  cases v <;> by_cases h : t * 2 ^ a ≤ c <;> simp [analyticAccept, h]

theorem primrec_analyticAccept : Primrec analyticAccept := by
  have hp : Primrec₂ (fun m n : ℕ => m ^ n) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have ht : Primrec (fun z : Bool × ℕ × ℕ × ℕ => z.2.1) := Primrec.fst.comp .snd
  have ha : Primrec (fun z : Bool × ℕ × ℕ × ℕ => z.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  have hc : Primrec (fun z : Bool × ℕ × ℕ × ℕ => z.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .snd)
  have hle := Primrec.nat_le.comp (Primrec.nat_mul.comp ht (hp.comp (.const 2) ha)) hc
  exact Primrec.cond .fst
    (Primrec.ite hle (Primrec.option_some.comp ha) (Primrec.const none)) (Primrec.const none)

/-- The candidate, precision index and point index are paired as a single
natural number to ensure every triple occurs. -/
def analyticStage (T : ℕ) (C : ℕ → ℕ) (V : ℕ × ℕ → Bool) (s : ℕ) : Option ℕ :=
  analyticAccept (V (s.unpair.1,s.unpair.2.unpair.1), T, s.unpair.1, C s.unpair.2.unpair.2)

variable {α : Type} [Primcodable α]

theorem computable_analyticStage {T : α → ℕ} {C : α → ℕ → ℕ} {V : α → ℕ × ℕ → Bool}
    (hT : Computable T) (hC : Computable₂ C) (hV : Computable₂ V) :
    Computable₂ fun x => analyticStage (T x) (C x) (V x) := by
  have ha : Computable (fun z : α × ℕ => z.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp .snd)
  have hu : Computable (fun z : α × ℕ => z.2.unpair.2.unpair) :=
    Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp .snd))
  exact primrec_analyticAccept.to_comp.comp
    ((hV.comp .fst (ha.pair (Computable.fst.comp hu))).pair
      ((hT.comp .fst).pair (ha.pair (hC.comp .fst (Computable.snd.comp hu)))))

/-- The eligible derivative orders need only have minimum equal to the
rank. This allows tests for the completed and uncompleted functions. -/
theorem computable_affine_rank_of_isLeast
    (E : α → WeierstrassCurve ℚ) [∀ x, Module.Finite ℤ (E x).toAffine.Point]
    (points : ∀ x, ℕ → (E x).toAffine.Point) (hpoints : ∀ x, Function.Surjective (points x))
    (ht : Computable fun x => Nat.card (killed (E x).toAffine.Point 2))
    (D : α → ℕ × ℕ → Bool) (hD : Computable₂ D)
    (hd : ∀ x i j, D x (i,j) = true ↔
      ∃ y : (E x).toAffine.Point, (2 : ℕ) • y = points x i - points x j)
    (V : α → ℕ × ℕ → Bool) (hV : Computable₂ V)
    (hv : ∀ x, IsLeast {a : ℕ | ∃ i, V x (a,i) = true} (Module.finrank ℤ (E x).toAffine.Point)) :
    Computable fun x => Module.finrank ℤ (E x).toAffine.Point := by
  have hc := computable_initialClasses (G := fun x => (E x).toAffine.Point) points 2 hD hd
  apply computable_of_stages (computable_analyticStage ht hc hV)
  · intro x i r h
    obtain ⟨hv', hc', hr⟩ := analyticAccept_iff.mp h
    have ht' := card_killed_fg_pos (E x).toAffine.Point Nat.two_pos
    have hb := initialClasses_le (E x).toAffine.Point (points x) Nat.two_pos i.unpair.2.unpair.2
    refine hr.symm.trans (le_antisymm ?_ ((hv x).2 ⟨_, hv'⟩))
    exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
      (Nat.le_of_mul_le_mul_left (hc'.trans hb) ht')
  · intro x
    let a := Module.finrank ℤ (E x).toAffine.Point
    obtain ⟨i, hi⟩ := (hv x).1
    obtain ⟨j, hj⟩ := initialClasses_exhaust (E x).toAffine.Point (points x) (hpoints x) Nat.two_pos
    refine ⟨Nat.pair a (Nat.pair i j), a, ?_⟩
    simp only [analyticStage, Nat.unpair_pair]
    exact analyticAccept_iff.mpr ⟨hi, (hj j le_rfl).ge, rfl⟩

/-- Conditional on the explicit analytic inputs, this independent route
uses neither Selmer orders nor the finiteness of Sha. -/
theorem computable_affine_rank_of_tests (bsd : BSD.MainStatement)
    (E : α → WeierstrassCurve ℚ) (hE : ∀ x, (E x).IsElliptic)
    [∀ x, Module.Finite ℤ (E x).toAffine.Point]
    (L : α → ℂ → ℂ) (hL : ∀ x, EllipticRank.IsLFunction (E x) (L x))
    (points : ∀ x, ℕ → (E x).toAffine.Point) (hpoints : ∀ x, Function.Surjective (points x))
    (ht : Computable fun x => Nat.card (killed (E x).toAffine.Point 2))
    (D : α → ℕ × ℕ → Bool) (hD : Computable₂ D)
    (hd : ∀ x i j, D x (i,j) = true ↔
      ∃ y : (E x).toAffine.Point, (2 : ℕ) • y = points x i - points x j)
    (V : α → ℕ × ℕ → Bool) (hV : Computable₂ V)
    (hv : ∀ x a, (∃ i : ℕ, V x (a,i) = true) ↔ iteratedDeriv a (L x) 1 ≠ 0) :
    Computable fun x => Module.finrank ℤ (E x).toAffine.Point := by
  apply computable_affine_rank_of_isLeast E points hpoints ht D hD hd V hV
  intro x
  have h := rank_isLeast_derivative bsd (E x) (hE x) (L x) (hL x)
  exact ⟨(hv x _).mpr h.1, fun a ha => h.2 ((hv x a).mp ha)⟩

end EffectiveBSD.Kummer
