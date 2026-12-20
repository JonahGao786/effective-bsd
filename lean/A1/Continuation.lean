/-
Adapted for Lean 4.34.1 from Deicyde/diophantine-z-q at
498e451f0c602c018d511593813d702197048412, Apache-2.0, see LICENSE.
ZInQKernel sources: Hypotheses/CR3Literature.
Modified imports and scope. Only declarations for the CM L-series are included.
-/
import A1.Local
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
namespace ZInQ.Literature
open WeierstrassCurve
/-- `F` is an entire continuation of `L(E, s)` from the half-plane `Re s > 3/2`. -/
def IsLContinuation (E : WeierstrassCurve ℚ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s

/-- Two entire continuations agree everywhere (identity theorem), so the Props below do not
depend on the choice of `F`. -/
theorem IsLContinuation.eq {E : WeierstrassCurve ℚ} {F G : ℂ → ℂ} (hF : IsLContinuation E F)
    (hG : IsLContinuation E G) : F = G := by
  have hU : {s : ℂ | 3 / 2 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hev : F =ᶠ[nhds (2 : ℂ)] G :=
    Filter.mem_of_superset hU fun s hs => (hF.2 s hs).trans (hG.2 s hs).symm
  funext z
  have hFa := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF.1
  have hGa := Complex.analyticOnNhd_univ_iff_differentiable.mpr hG.1
  exact hFa.eqOn_of_preconnected_of_eventuallyEq hGa isPreconnected_univ (Set.mem_univ 2) hev
    (Set.mem_univ z)
def RootNumberVanishing : Prop :=
  ∀ d : ℕ, d % 8 = 5 → Squarefree d → ∀ F : ℂ → ℂ,
    IsLContinuation (shortCurve (-(d : ℚ) ^ 2)) F → F 1 = 0
def HeckeContinuation : Prop :=
  ∀ d : ℕ, d ≠ 0 → ∃ F : ℂ → ℂ, IsLContinuation (shortCurve (-(d : ℚ) ^ 2)) F

/-! ### The functional equation with root number `−1` -/

/-- The completed L-function `Λ(s) = N^{s/2} (2π)^{−s} Γ(s) F(s)` for conductor `N`. -/
noncomputable def completedL (N : ℕ) (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s * F s

/-- **Functional equation of `L(C_d, s)` for `d ≡ 5 (mod 8)`, on the strip `0 < Re s < 2`**:
`Λ(2 − s) = −Λ(s)` for `0 < Re s < 2`, with conductor `N = 32 d²`. Literature: Deuring (CM,
Hecke L-function of `ℚ(i)`) for the functional equation; conductor `32 d²` for odd squarefree
`d`; root number `−1` for `d ≡ 5, 6, 7 (mod 8)` (Birch–Stephens, Topology 5 (1966)).

Why the strip: Mathlib's `Complex.Gamma` takes the junk value `0` at `0, −1, −2, …`
(`Complex.Gamma_zero`, `Complex.Gamma_neg_nat_eq_zero`), whereas the true `Γ` has poles there.
For all `s` the identity would say at `s = 0` that `Λ(2) = −Λ(0) = 0`, that is `L(C_d, 2) = 0`,
which is false (`L(C_d, 2)` is a nonzero absolutely convergent Euler product). On
`0 < Re s < 2` both `Γ(s)` and `Γ(2 − s)` take their true values, so the Prop is a consequence
of the textbook functional equation; it is used only at `s = 1`. -/
def FunctionalEquation5 : Prop :=
  ∀ d : ℕ, d % 8 = 5 → Squarefree d → ∀ F : ℂ → ℂ,
    IsLContinuation (shortCurve (-(d : ℚ) ^ 2)) F →
      ∀ s : ℂ, 0 < s.re → s.re < 2 →
        completedL (32 * d ^ 2) F (2 - s) = -completedL (32 * d ^ 2) F s

/-- The functional equation at the centre `s = 1` gives `Λ(1) = 0`, hence `L(C_d, 1) = 0`. -/
theorem rootNumberVanishing_of_functionalEquation (h : FunctionalEquation5) :
    RootNumberVanishing := by
  intro d hd hsq F hF
  have h1 := h d hd hsq F hF 1 (by norm_num) (by norm_num)
  norm_num only at h1
  have h2 : completedL (32 * d ^ 2) F 1 = 0 := by linear_combination h1 / 2
  simp only [completedL, Complex.Gamma_one, mul_one] at h2
  have hN : ((32 * d ^ 2 : ℕ) : ℂ) ≠ 0 := by
    have : d ≠ 0 := by omega
    exact_mod_cast (by positivity : 32 * d ^ 2 ≠ 0)
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num) |>.mpr hN)
    · exact absurd h4 (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num) |>.mpr hpi)
  · exact h3

end ZInQ.Literature
