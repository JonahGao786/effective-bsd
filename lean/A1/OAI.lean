/-
Bridge between the prime-indexed Euler-product statement of OAI and the
Mathlib Dirichlet series for the congruent-number elliptic curves.
-/
import A1.Central
import A1.Evaluation
import A1.Padic
import OAI.NumberTheory.EllipticRank.Statement

open ZInQ ZInQ.Literature
open OAI.NumberTheory.EllipticRank

namespace EffectiveBSD.CM

/-- A single factor agrees with the Dirichlet subseries over prime powers. -/
theorem localFactor_eq {d : ℕ} (hsq : Squarefree d) {s : ℂ} (hs : 3 / 2 < s.re)
    (p : Nat.Primes) :
    localFactor (shortCurve (-(d : ℚ) ^ 2)) s p =
      ∑' k, LSeries.term (coeffs (shortCurve (-(d : ℚ) ^ 2))) s ((p : ℕ) ^ k) := by
  let _ : Fact (p : ℕ).Prime := ⟨p.property⟩
  rw [prime_power_eval hsq hs]
  unfold localFactor
  dsimp only
  rw [PadicModel.localPolynomial_eq _ hsq]

/-- Actual convergence of the Euler product in Re s > 3/2, including all bad primes. -/
theorem euler_product {d : ℕ} (hsq : Squarefree d) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasProd (localFactor (shortCurve (-(d : ℚ) ^ 2)) s)
      ((shortCurve (-(d : ℚ) ^ 2)).LSeries s) := by
  rw [funext (localFactor_eq hsq hs)]
  exact hasProd_subseries (summable_cd hsq hs)

/-- For squarefree d, the two analytic specifications coincide. -/
theorem isLFunction_iff {d : ℕ} (hsq : Squarefree d) {F : ℂ → ℂ} :
    IsLFunction (shortCurve (-(d : ℚ) ^ 2)) F ↔
      IsLContinuation (shortCurve (-(d : ℚ) ^ 2)) F := by
  constructor
  · intro hF
    exact ⟨hF.1, fun s hs => (hF.2 s hs).unique (euler_product hsq hs)⟩
  · intro hF
    exact ⟨hF.1, fun s hs => by rw [hF.2 s hs]; exact euler_product hsq hs⟩

/-- The exact central vanishing theorem in the upstream language. -/
theorem central_vanishing_OAI {d : ℕ} (hd : d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7)
    (hsq : Squarefree d) {F : ℂ → ℂ}
    (hF : IsLFunction (shortCurve (-(d : ℚ) ^ 2)) F) : F 1 = 0 :=
  central_vanishing hd hsq ((isLFunction_iff hsq).mp hF)

/-- Existence of a central zero using the actual OAI Euler product. -/
theorem exists_central_zero_OAI {d : ℕ} (hd : d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7)
    (hsq : Squarefree d) :
    ∃ F : ℂ → ℂ, IsLFunction (shortCurve (-(d : ℚ) ^ 2)) F ∧ F 1 = 0 := by
  obtain ⟨F, hF, hz⟩ := exists_central_zero hd hsq
  exact ⟨F, (isLFunction_iff hsq).mpr hF, hz⟩

end EffectiveBSD.CM
