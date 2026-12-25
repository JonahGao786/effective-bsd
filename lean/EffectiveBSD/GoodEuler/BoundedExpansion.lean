/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.SeriesDilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Closure of Dirichlet expansions with an effective bound at the zero cusp

For dilation by a positive integer d, the bound H*t² for all t>0
changes to d²*H*t². This is independent of any coefficients of the
unknown Euler polynomials.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

def BoundedExpansion (r H : ℝ) (L : ℂ → ℂ) : Prop :=
  ∃ a : ℕ → ℂ, a 0 = 0 ∧
    (∀ s : ℂ, r < s.re → LSeriesHasSum a s (L s)) ∧
    ∀ t : ℝ, 0 < t → ∃ z : ℂ, HasSum (expTerm a t) z ∧ ‖z‖ ≤ H*t^2

namespace BoundedExpansion

variable {r H H' : ℝ} {L L' : ℂ → ℂ}

theorem mono (h : BoundedExpansion r H L) (hle : H ≤ H') : BoundedExpansion r H' L := by
  obtain ⟨a, h₀, hd, he⟩ := h
  refine ⟨a, h₀, hd, fun t ht => ?_⟩
  obtain ⟨z, hs, hb⟩ := he t ht
  exact ⟨z, hs, hb.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg t))⟩

theorem add (h : BoundedExpansion r H L) (h' : BoundedExpansion r H' L') :
    BoundedExpansion r (H+H') (fun s => L s + L' s) := by
  obtain ⟨a, h₀, hd, he⟩ := h
  obtain ⟨b, h₀', hd', he'⟩ := h'
  refine ⟨a+b, by simp [h₀,h₀'], fun s hs => (hd s hs).add (hd' s hs), fun t ht => ?_⟩
  obtain ⟨z, hs, hb⟩ := he t ht
  obtain ⟨z', hs', hb'⟩ := he' t ht
  refine ⟨z+z', ?_, ?_⟩
  · unfold expTerm
    simpa only [expTerm, Pi.add_apply, add_mul] using hs.add hs'
  · rw [add_mul]
    exact (norm_add_le z z').trans (add_le_add hb hb')

theorem smul (h : BoundedExpansion r H L) (c : ℂ) :
    BoundedExpansion r (‖c‖*H) (fun s => c * L s) := by
  obtain ⟨a, h₀, hd, he⟩ := h
  refine ⟨c • a, by simp [h₀], fun s hs => (hd s hs).smul c, fun t ht => ?_⟩
  obtain ⟨z, hs, hb⟩ := he t ht
  refine ⟨c*z, ?_, ?_⟩
  · unfold expTerm
    simpa only [expTerm, Pi.smul_apply, smul_eq_mul, mul_assoc] using HasSum.mul_left c hs
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg c)

theorem scale (h : BoundedExpansion r H L) {d : ℕ} (hd : 0 < d) :
    BoundedExpansion r (H*d^2) (fun s => (d : ℂ)^(-s)*L s) := by
  obtain ⟨a, h₀, hdir, he⟩ := h
  refine ⟨dilate d a, by simp [h₀], fun s hs => hasSum_dilate_dirichlet hd (hdir s hs),
    fun t ht => ?_⟩
  obtain ⟨z, hs, hb⟩ := he (d*t) (by positivity)
  exact ⟨z, hasSum_dilate_exp hd hs, by rw [mul_assoc, ← mul_pow]; exact hb⟩

theorem quadratic (h : BoundedExpansion r H L) (hH : 0 ≤ H)
    {p : ℕ} (hp : 0 < p) (a b : ℂ) (ha : ‖a‖ ≤ p) (hb : ‖b‖ ≤ p) :
    BoundedExpansion r (H * (1 + (p : ℝ)^3 + p^5))
      (fun s => L s * (1 - a * (p : ℂ)^(-s) + b * ((p : ℂ)^(-s))^2)) := by
  have h₁ := (h.add ((h.scale hp).smul (-a))).add (((h.scale hp).scale hp).smul b)
  have he : (fun s => L s + -a * ((p : ℂ)^(-s) * L s) +
      b * ((p : ℂ)^(-s) * ((p : ℂ)^(-s) * L s))) =
      (fun s => L s * (1 - a * (p : ℂ)^(-s) + b * ((p : ℂ)^(-s))^2)) := by
    funext s
    ring
  rw [he] at h₁
  refine h₁.mono ?_
  rw [norm_neg]
  have h₂ := mul_le_mul_of_nonneg_right ha (show 0 ≤ H*p^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hb (show 0 ≤ H*p^2*p^2 by positivity)
  linarith

end BoundedExpansion

end EffectiveBSD.GoodEuler
