/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.FiniteCorrection
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Uniqueness of the level and sign in the completed functional equation

The completion scale is compared by analytic continuation. The initial
nonvanishing needed for cancellation follows from the limit of our
incomplete Dirichlet series at positive infinity.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open RationalPoints OAI.NumberTheory.RankCircuits Filter
open scoped Topology

def conductorScale (N : ℕ) (s : ℂ) := (N : ℂ) ^ (s/2)

theorem conductorScale_diff {N : ℕ} (hN : 0 < N) :
    Differentiable ℂ (conductorScale N) :=
  (differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl (by exact_mod_cast hN.ne'))

theorem conductorScale_ne {N : ℕ} (hN : 0 < N) (s : ℂ) :
    conductorScale N s ≠ 0 := by
  rw [conductorScale, Complex.cpow_def_of_ne_zero (by exact_mod_cast hN.ne')]
  exact Complex.exp_ne_zero _

theorem eventually_L_ne {E : WeierstrassCurve ℚ} [hE : E.IsElliptic]
    {L : ℂ → ℂ} (hL : HW.IsLFunction E L) : ∀ᶠ x : ℝ in atTop, L x ≠ 0 := by
  obtain ⟨m,rfl⟩ := curve_surjective E
  have hab : LSeries.abscissaOfAbsConv (complexCoeff m) < ⊤ :=
    (incomplete_summable m (s := (4 : ℂ)) (by norm_num)).abscissaOfAbsConv_le.trans_lt
      (EReal.coe_lt_top _)
  have ht := LSeries.tendsto_atTop hab
  rw [complexCoeff_one] at ht
  filter_upwards [eventually_gt_atTop (3 : ℝ), ht.eventually_ne one_ne_zero] with x hx hn
  have he := corrected_eq_series m L hL (s := (x : ℂ)) hx
  intro hz
  apply hn
  rw [← he, corrected, Pi.mul_apply, hz, zero_mul]

/-- The standard upstream specification with its witnesses N and w visible. -/
structure CompletionData (E : WeierstrassCurve ℚ) (N : ℕ) (w : ℂ) (L Λ : ℂ → ℂ) : Prop where
  full : HW.IsLFunction E L
  entire : Differentiable ℂ Λ
  pos : 0 < N
  normalize (s : ℂ) : 0 < s.re →
    Λ s = conductorScale N s * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s
  sign : w = 1 ∨ w = -1
  reflect (s : ℂ) : Λ (2 - s) = w * Λ s

def HasLevel (E : WeierstrassCurve ℚ) (N : ℕ) : Prop :=
  ∃ w L Λ, CompletionData E N w L Λ

namespace CompletionData

variable {E : WeierstrassCurve ℚ} {M N : ℕ} {v w : ℂ} {F G L Λ : ℂ → ℂ}

theorem isCompletion (h : CompletionData E N w L Λ) : HW.IsCompletion E L Λ :=
  ⟨h.full, h.entire, ⟨N, h.pos, h.normalize⟩, w, h.sign, h.reflect⟩

theorem cross (h : CompletionData E N w L Λ) (k : CompletionData E M v F G) :
    (fun s => Λ s * conductorScale M s) = (fun s => G s * conductorScale N s) := by
  have hd := h.entire.mul (conductorScale_diff k.pos)
  have kd := k.entire.mul (conductorScale_diff h.pos)
  refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2)
    (fun z _ => hd.analyticAt z) (fun z _ => kd.analyticAt z) ?_
  have he : ∀ᶠ s : ℂ in 𝓝 2, 3/2 < s.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : (3:ℝ)/2 < (2:ℂ).re))
  filter_upwards [he] with s hs
  have h₀ : 0 < s.re := by linarith
  rw [h.normalize s h₀, k.normalize s h₀, (h.full.2 s hs).unique (k.full.2 s hs)]
  ring

theorem somewhere_ne [E.IsElliptic] (h : CompletionData E N w L Λ) : ∃ z : ℂ, Λ z ≠ 0 := by
  obtain ⟨x,hx,he⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_L_ne h.full)).exists
  refine ⟨(x : ℂ), ?_⟩
  rw [h.normalize _ hx]
  have hz : 2 * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (conductorScale_ne h.pos _)
    (by rw [Complex.cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _))
    (Complex.Gamma_ne_zero_of_re_pos (s := (x : ℂ)) hx)) he

private theorem cross_reflected [E.IsElliptic]
    (h : CompletionData E N w L Λ) (k : CompletionData E M v F G) :
    (fun s => w * conductorScale M (2-s) * conductorScale N s) =
      (fun s => v * conductorScale N (2-s) * conductorScale M s) := by
  obtain ⟨z,hz⟩ := h.somewhere_ne
  have line : Differentiable ℂ (fun s : ℂ => 2-s) := by fun_prop
  have hN := conductorScale_diff h.pos
  have hM := conductorScale_diff k.pos
  have h₁ : Differentiable ℂ (fun s => w * conductorScale M (2-s) * conductorScale N s) :=
    ((differentiable_const w).mul (hM.comp line)).mul hN
  have h₂ : Differentiable ℂ (fun s => v * conductorScale N (2-s) * conductorScale M s) :=
    ((differentiable_const v).mul (hN.comp line)).mul hM
  refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := z)
    (fun s _ => h₁.analyticAt s) (fun s _ => h₂.analyticAt s) ?_
  filter_upwards [(h.entire.continuous.continuousAt.eventually_ne hz)] with s hs
  have he : Λ s * conductorScale M s = G s * conductorScale N s := congrFun (h.cross k) s
  have hr : Λ (2-s) * conductorScale M (2-s) = G (2-s) * conductorScale N (2-s) :=
    congrFun (h.cross k) (2-s)
  rw [h.reflect, k.reflect] at hr
  apply mul_left_cancel₀ hs
  calc
    _ = (w * Λ s * conductorScale M (2-s)) * conductorScale N s := by ring
    _ = v * conductorScale N (2-s) * (G s * conductorScale N s) := by rw [hr]; ring
    _ = _ := by rw [← he]; ring

theorem unique [E.IsElliptic]
    (h : CompletionData E N w L Λ) (k : CompletionData E M v F G) : N = M ∧ w = v := by
  have he := h.cross_reflected k
  have hw : w = v := by
    have h₁ : w * conductorScale M (2-1) * conductorScale N 1 =
        v * conductorScale N (2-1) * conductorScale M 1 := congrFun he 1
    rw [show (2:ℂ)-1=1 by norm_num, mul_right_comm v] at h₁
    exact mul_right_cancel₀ (conductorScale_ne k.pos 1)
      (mul_right_cancel₀ (conductorScale_ne h.pos 1) h₁)
  refine ⟨?_,hw⟩
  have h₀ : w * conductorScale M (2-0) * conductorScale N 0 =
      v * conductorScale N (2-0) * conductorScale M 0 := congrFun he 0
  have hn : w ≠ 0 := by rcases h.sign with hw | hw <;> simp [hw]
  rw [← hw] at h₀
  have h' : w * (M : ℂ) = w * (N : ℂ) := by simpa [conductorScale] using h₀
  exact_mod_cast (mul_left_cancel₀ hn h').symm

end CompletionData

theorem HasLevel.unique {E : WeierstrassCurve ℚ} [E.IsElliptic] {N M : ℕ}
    (h : HasLevel E N) (k : HasLevel E M) : N = M := by
  obtain ⟨_,_,_,h⟩ := h
  obtain ⟨_,_,_,k⟩ := k
  exact (h.unique k).1

end EffectiveBSD.GoodEuler
