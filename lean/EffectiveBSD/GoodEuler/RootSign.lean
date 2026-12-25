/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.LevelUniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! An exact root sign from the order of vanishing. -/

namespace EffectiveBSD.GoodEuler

open Filter ZCode
open scoped Topology

def signCode : ℕ → ZCode
  | 0 => lit 1
  | n+1 => neg (signCode n)

theorem prim_signCode : Primrec signCode := by
  have hg : Primrec₂ fun (_ : ℕ) (z : ZCode) => neg z := Primrec₂.mk (prim_neg.comp .snd)
  refine (Primrec.nat_rec₁ (lit 1) hg).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg neg ih

@[simp] theorem val_signCode (n : ℕ) : val (signCode n) = (-1 : ℤ)^n := by
  induction n with
  | zero => simp [signCode]
  | succ n ih => simp [signCode, ih, pow_succ]

namespace CompletionData

variable {E : WeierstrassCurve ℚ} {N : ℕ} {w : ℂ} {L Λ : ℂ → ℂ}

theorem order_eq (h : CompletionData E N w L Λ) :
    analyticOrderAt Λ 1 = analyticOrderAt L 1 := by
  let d := 2 * (Real.pi : ℂ)
  have hd : d ≠ 0 := by
    unfold d
    exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
  have hd' : Differentiable ℂ (fun s : ℂ => d ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl hd)
  have hg : AnalyticAt ℂ Complex.Gamma 1 := by
    have hg' := Complex.differentiable_one_div_Gamma.analyticAt 1
    have hh := hg'.inv (by simp)
    change AnalyticAt ℂ (fun s => ((Complex.Gamma s)⁻¹)⁻¹) 1 at hh
    simpa only [inv_inv] using hh
  let B := fun s : ℂ => conductorScale N s * d ^ (-s) * Complex.Gamma s
  have hb : AnalyticAt ℂ B 1 :=
    (((conductorScale_diff h.pos).analyticAt 1).mul (hd'.analyticAt 1)).mul hg
  have hb' : B 1 ≠ 0 := by
    unfold B
    rw [Complex.cpow_def_of_ne_zero hd, Complex.Gamma_one, mul_one]
    exact mul_ne_zero (conductorScale_ne h.pos _) (Complex.exp_ne_zero _)
  have he : Λ =ᶠ[𝓝 1] B * L := by
    have hpos : ∀ᶠ s : ℂ in 𝓝 1, 0 < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp : 0 < (1 : ℂ).re))
    exact hpos.mono fun s hs => h.normalize s hs
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hb (h.full.1.analyticAt 1),
    hb.analyticOrderAt_eq_zero.mpr hb', zero_add]

theorem root_sign (h : CompletionData E N w L Λ) {r : ℕ}
    (hr : analyticOrderAt L 1 = r) : w = (-1 : ℂ)^r := by
  have hne := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (h.entire.analyticAt 1)).mp
    (h.order_eq.trans hr)).2
  have he : iteratedDeriv r (fun s : ℂ => Λ (2-s)) 1 =
      iteratedDeriv r (fun s : ℂ => w * Λ s) 1 :=
    congrArg (fun f : ℂ → ℂ => iteratedDeriv r f 1) (funext h.reflect)
  simp only [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field,
    show (2:ℂ)-1=1 by norm_num, smul_eq_mul] at he
  exact (mul_right_cancel₀ hne he).symm

theorem signCode_eq (h : CompletionData E N w L Λ) {r : ℕ}
    (hr : analyticOrderAt L 1 = r) : (val (signCode r) : ℂ) = w := by
  simp [h.root_sign hr]

end CompletionData

end EffectiveBSD.GoodEuler
