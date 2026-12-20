/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A single computable approximation family for the central value of every
squarefree congruent-number twist, with the OpenAI Euler-product definition.
-/
import A3.Character
import A3.Detect
import A3.EffectiveLattice
import A3.Transfer

open ZInQ ZInQ.Contrib.HeckeFE OAI.NumberTheory.EllipticRank

namespace EffectiveBSD.A3

theorem comp_oddBase : Computable oddBase :=
  nite (p := fun d : ℕ => d % 2 = 0) (neqNat (nmod .id (.const 2)) (.const 0))
    (ndiv .id (.const 2)) .id

abbrev modulus (d : ℕ) := 4 * oddBase d

theorem comp_modulus : Computable modulus := nmul (.const 4) comp_oddBase

theorem modulus_ne_zero {d : ℕ} (hsq : Squarefree d) : modulus d ≠ 0 :=
  mul_ne_zero (by norm_num) (oddBase_sq hsq).ne_zero

noncomputable def coeff (d i j : ℕ) : ℂ :=
  (1 / 4) * (CQ.val (symbolCode (i ^ 2 + j ^ 2) (oddBase d)) *
    localU d ((i : ZMod 4), (j : ZMod 4)))

theorem coeff_eq {d : ℕ} (hsq : Squarefree d) (i j : ℕ) :
    coeff d i j =
      character d (((i : ℤ) : ZMod (modulus d)), ((j : ℤ) : ZMod (modulus d))) := by
  have : NeZero (oddBase d) := ⟨(oddBase_sq hsq).ne_zero⟩
  rw [coeff, val_symbolCode _ (oddBase_sq hsq), character, cdCharU_intCast _ ((i : ℤ), (j : ℤ))]
  simp only [Nat.cast_add, Nat.cast_pow, Int.cast_natCast]

theorem approx_coeff {α : Type} [Primcodable α] {d i j : α → ℕ}
    (hd : Computable d) (hi : Computable i) (hj : Computable j) :
    Approx (fun x => coeff (d x) (i x) (j x)) := by
  have hu : Approx (fun x => localU (d x) ((i x : ZMod 4), (j x : ZMod 4))) := by
    simp only [localU, ite_apply]
    refine Approx.ite (p := fun x => d x % 2 = 0)
      (neqNat (nmod hd (.const 2)) (.const 0)) ?_ ?_
    · exact (approx_table evenCode hi hj).of_eq fun _ => val_evenCode _
    · exact (approx_table unitCode hi hj).of_eq fun _ => val_unitCode _
  have hn := nadd (npow hi (.const 2)) (npow hj (.const 2))
  have hs := Approx.of_code (comp_symbolCode.comp hn (comp_oddBase.comp hd))
  have h4 : Approx (fun _ : α => (1 / 4 : ℂ)) := by
    simpa using (Approx.one (α := α)).divNat (.const 4)
  exact h4.mul (hs.mul hu)

noncomputable def block (d i j : ℕ) : ℂ :=
  coeff d i j * ((Real.pi : ℂ) *
    gaussLambda (shift (modulus d - 1) i) (shift (modulus d - 1) j) 1)

noncomputable def scaledValue (d : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (modulus d), ∑ j ∈ Finset.range (modulus d), block d i j

noncomputable def value (d : ℕ) : ℂ := scaledValue d / (modulus d : ℂ)

theorem approx_scaledValue : Approx scaledValue := by
  have hd : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Computable.fst.comp .fst
  have hi : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Computable.snd.comp .fst
  have hj : Computable (fun p : (ℕ × ℕ) × ℕ => p.2) := .snd
  have h : Approx (fun p : (ℕ × ℕ) × ℕ => block p.1.1 p.1.2 p.2) :=
    (approx_coeff hd hi hj).mul (approx_block (nsub (comp_modulus.comp hd) (.const 1)) hi hj)
  exact Approx.sum_range (Approx.sum_range h (comp_modulus.comp .fst)) comp_modulus

theorem approx_value : Approx value := approx_scaledValue.divNat comp_modulus

theorem shift_fin {M : ℕ} (hM : M ≠ 0) (i : Fin M) :
    shift (M - 1) i.val = (i.val : ℝ) / M := by
  rw [shift, Nat.sub_add_cancel (Nat.pos_of_ne_zero hM), Nat.mod_eq_of_lt i.isLt,
    ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel (Nat.pos_of_ne_zero hM)]

theorem scaledValue_eq {d : ℕ} (hsq : Squarefree d) :
    scaledValue d = (Real.pi : ℂ) * lambdaC (modulus d) (character d) 1 := by
  rw [scaledValue, lambdaC, Fintype.sum_prod_type, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [block, coeff_eq hsq, shift_fin (modulus_ne_zero hsq) i, shift_fin (modulus_ne_zero hsq) j]
  ring

theorem value_eq {d : ℕ} (hsq : Squarefree d) {F : ℂ → ℂ}
    (hF : IsLFunction (shortCurve (-(d : ℚ) ^ 2)) F) : value d = F 1 := by
  rw [value, scaledValue_eq hsq, ← scaled_center hsq hF]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (modulus_ne_zero hsq))

/-- A single computable sequence of Gaussian rational enclosures. Its error
guarantee applies to every entire continuation of the stated Euler product. -/
theorem central_enclosures :
    ∃ q : ℕ × ℕ → CQ, Computable q ∧ ∀ d k : ℕ, Squarefree d →
      ∀ F : ℂ → ℂ, IsLFunction (shortCurve (-(d : ℚ) ^ 2)) F →
        ‖F 1 - CQ.val (q (d,k))‖ ≤ 1 / ((k : ℝ) + 1) := by
  obtain ⟨q, hq, he⟩ := approx_value
  exact ⟨q, hq, fun d k hd _ hF => by rw [← value_eq hd hF]; exact he d k⟩

theorem semidecision :
    ∃ T : ℕ → ℕ → Bool, Computable₂ T ∧
      ∀ d : ℕ, Squarefree d → ∀ F : ℂ → ℂ, IsLFunction (shortCurve (-(d : ℚ) ^ 2)) F →
        ((∃ k, T d k = true) ↔ F 1 ≠ 0) := by
  obtain ⟨T,hT,hs⟩ := approx_value.nonzero
  exact ⟨T,hT,fun d hd _ hF => by rw [hs, value_eq hd hF]⟩

end EffectiveBSD.A3
