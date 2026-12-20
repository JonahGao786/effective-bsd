/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Stopping
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Representatives and generators from a doubling certificate

The first lemma extracts all classes by a finite sumset. The last
theorem is the abstract height descent for the rational implementation.
The height bounds are explicit premises.
-/

namespace EffectiveBSD.Descent
variable {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]

theorem two_summands [Fintype Q] (C : Finset Q)
    (h : Fintype.card Q < 2 * C.card) (x : Q) :
    ∃ a ∈ C, ∃ b ∈ C, x = a + b := by
  classical
  let f := fun y : Q => x - y
  have hf : Function.Injective f := fun _ _ hy => sub_right_injective hy
  have hc : (Finset.univ : Finset Q).card < C.card + (C.image f).card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, ← two_mul]
    exact h
  obtain ⟨a, ha⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ _) (Finset.subset_univ _) hc
  obtain ⟨ha, hb⟩ := Finset.mem_inter.mp ha
  obtain ⟨b, hc', rfl⟩ := Finset.mem_image.mp hb
  exact ⟨_, ha, b, hc', (sub_add_cancel x b).symm⟩

/-- A success at two gives representatives by pairwise addition. -/
theorem sums_of_accepts [Fintype Q] {t a b : ℕ} (π : G →+ Q) (points : Finset G)
    [DecidableEq Q]
    (bound : Fintype.card Q * a ≤ t * b)
    (hit : accepts 2 t (points.image π).card a b = true)
    (P : G) : ∃ R ∈ points, ∃ S ∈ points, π P = π (R + S) := by
  have hc : Fintype.card Q < 2 * (points.image π).card := by
    have h := lt_of_le_of_lt bound (accepts_iff.mp hit)
    exact Nat.lt_of_mul_lt_mul_right h
  obtain ⟨_, hr, _, hs, he⟩ := two_summands _ hc (π P)
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨R, hR, S, hS, by rw [map_add, he]⟩

/-- Product estimates for both translates save a square root.
A group containing all the small points and all representatives is the whole group. -/
theorem generation_bound (S : AddSubgroup G) (H : G → ℕ)
    (J K : ℚ) (hj : 0 ≤ J)
    (dup : ∀ P, (H P : ℚ) ^ 4 ≤ J * H (P + P))
    (represent : ∀ P, ∃ R ∈ S, (∃ Q, P - R = Q + Q) ∧
      (H (P + R) : ℚ) * H (P - R) ≤ K * (H P : ℚ)^2)
    (small : ∀ P, (H P : ℚ)^6 ≤ J^2 * K → P ∈ S)
    (positive : ∀ P, 0 < H P) : S = ⊤ := by
  classical
  apply top_unique
  intro X _
  by_contra hx
  have ex : ∃ n : ℕ, ∃ P : G, H P = n ∧ P ∉ S := ⟨H X, X, rfl, hx⟩
  obtain ⟨P, hp, hP⟩ := Nat.find_spec ex
  have least (Y : G) (hy : Y ∉ S) : (H P : ℚ)^4 ≤ (H Y : ℚ)^4 := by
    have hle : H P ≤ H Y := hp.trans_le (Nat.find_min' ex ⟨Y, rfl, hy⟩)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) _
  obtain ⟨R, hr, ⟨Y, hy⟩, add⟩ := represent P
  have hY : Y ∉ S := by
    intro h
    exact hP (by simpa only [← hy, sub_add_cancel] using S.add_mem (S.add_mem h h) hr)
  have hz : P + R = (Y + R) + (Y + R) := by
    rw [add_add_add_comm Y R Y R, ← hy, ← add_assoc, sub_add_cancel]
  have hZ : Y + R ∉ S := fun h => hY (by simpa using S.sub_mem h hr)
  have hm : (H P : ℚ)^4 ≤ J * H (P - R) := by
    rw [hy]
    exact (least Y hY).trans (dup _)
  have hp' : (H P : ℚ)^4 ≤ J * H (P + R) := by
    rw [hz]
    exact (least _ hZ).trans (dup _)
  apply hP
  apply small
  have hpos : 0 < (H P : ℚ) := by exact_mod_cast positive P
  apply le_of_mul_le_mul_right _ (pow_pos hpos 2)
  calc
    _ = (H P : ℚ)^4 * (H P : ℚ)^4 := by ring
    _ ≤ (J * H (P + R)) * (J * H (P - R)) := mul_le_mul hp' hm (by positivity) (by positivity)
    _ = J^2 * ((H (P + R) : ℚ) * H (P - R)) := by ring
    _ ≤ J^2 * (K * (H P : ℚ)^2) := mul_le_mul_of_nonneg_left add (sq_nonneg _)
    _ = _ := by ring

end EffectiveBSD.Descent
