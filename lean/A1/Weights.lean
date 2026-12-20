/-
The two residue computations for the finite parts of the CM characters.
-/
import A1.FourierThree

namespace ZInQ.Contrib.HeckeFE

theorem sq_mod_eight_of_mod_four {a b : ℤ} (h : a ≡ b [ZMOD 4]) :
    a ^ 2 ≡ b ^ 2 [ZMOD 8] := by
  obtain ⟨k, hk⟩ := h.dvd
  have hb : b = a + 4 * k := by omega
  rw [hb]
  exact Int.modEq_of_dvd ⟨k * (a + 2 * k), by ring⟩

/-- Each coordinate modulo 4 determines its square modulo 8. -/
theorem norm_mod_eight {n : ℕ} {q : ℤ × ℤ} (hq : q ∈ normFiber n) :
    ((q.1 : ZMod 4).val ^ 2 + (q.2 : ZMod 4).val ^ 2) % 8 = n % 8 := by
  have hq4 : ∀ x : ℤ, ((x : ZMod 4).val : ℤ) ^ 2 ≡ x ^ 2 [ZMOD 8] := fun x => by
    apply sq_mod_eight_of_mod_four
    rw [ZMod.val_intCast]
    exact Int.emod_emod_of_dvd x (dvd_refl _)
  have h := (hq4 q.1).add (hq4 q.2)
  rw [mem_normFiber.mp hq] at h
  apply Int.natCast_modEq_iff.mp
  push_cast
  exact h

/-- The nonzero terms are precisely of opposite coordinate parity. -/
theorem unitG_support :
    ∀ a b : ZMod 4, (a.val ^ 2 + b.val ^ 2) % 8 = 1 ∨ (a.val ^ 2 + b.val ^ 2) % 8 = 5 ∨
      unitG (a, b) = 0 := by
  decide

/-- On a norm fiber, transport (N/e) to (e/N) and incorporate the factor (2/N)
when the conductor contains an extra factor at 2. -/
theorem weighted_jacobi {e n : ℕ} (ho : Odd e) {q : ℤ × ℤ} (hq : q ∈ normFiber n) :
    (jacobiSym (q.1 ^ 2 + q.2 ^ 2) e : ℂ) * unitOf ((q.1 : ZMod 4), (q.2 : ZMod 4)) =
      (jacobiSym e n : ℂ) * unitOf ((q.1 : ZMod 4), (q.2 : ZMod 4)) ∧
    (jacobiSym (q.1 ^ 2 + q.2 ^ 2) e : ℂ) * evenUnitOf ((q.1 : ZMod 4), (q.2 : ZMod 4)) =
      (jacobiSym ((2 * e : ℕ) : ℤ) n : ℂ) * unitOf ((q.1 : ZMod 4), (q.2 : ZMod 4)) := by
  rw [mem_normFiber.mp hq, unitOf_eq_unitG, evenUnitOf, evenUnitG]
  simp only [norm_mod_eight hq]
  have h := unitG_support (q.1 : ZMod 4) (q.2 : ZMod 4)
  rw [norm_mod_eight hq] at h
  by_cases hu : unitG ((q.1 : ZMod 4), (q.2 : ZMod 4)) = 0
  · simp [hu]
  have hr : n % 8 = 1 ∨ n % 8 = 5 := h.imp_right (fun h' => h'.resolve_right hu)
  have hn4 : n % 4 = 1 := by omega
  have hn2 : n % 2 ≠ 0 := by omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hn4 ho]
  refine ⟨rfl, ?_⟩
  rw [Int.natCast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
    jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
  rcases hr with hr | hr <;> simp [hn2, hr]

end ZInQ.Contrib.HeckeFE
