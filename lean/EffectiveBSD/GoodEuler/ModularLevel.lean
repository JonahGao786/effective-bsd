/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
The completion argument specializes OAI.NumberTheory.RankCircuits.XL.Classic.Completion
from OpenAI's mathematics release 25d68c071b4859f800ddbe07a3d51f37830104d2,
keeping the original level visible.
-/
import EffectiveBSD.GoodEuler.LevelUniqueness
import EffectiveBSD.GoodEuler.AtlasProfile
import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence

/-! A level bound for any analytic completion also bounds the modular level. -/

noncomputable section

namespace EffectiveBSD.GoodEuler

open RationalPoints OAI.NumberTheory.RankCircuits
open XL.Classic XL.Classic.Cadence UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)

variable {E : WeierstrassCurve ℚ} {A : Atlas} {N M U : ℕ}

/-- A modular form at level N yields a completion with exactly this scale. -/
theorem strongAt_hasLevel (hA : A.StrongAt N)
    (hp : ∀ p : Nat.Primes, primePolynomial E p = A.poly p) : HasLevel E N := by
  let _ : NeZero N := ⟨hA.pos.ne'⟩
  obtain ⟨f, hs, hfr⟩ := hA.cusp
  change Score f A.tune at hs
  have hL : HW.Euler E (plain f) := by
    intro s hσ
    rw [plain_eq hs hσ]
    have he : HW.localFactor E s = fun p =>
        ((A.poly p).eval₂ (Int.castRingHom ℂ) ((p.val : ℂ)^(-s)))⁻¹ := by
      funext p
      rw [localFactor_eq, localDenom, hp]
    rw [he]
    exact A.euler hσ
  have hm (w : ℂ) (hw : w = 1 ∨ w = -1) (he : fricke N f = -w • (f : ℍ → ℂ)) :
      HasLevel E N := by
    obtain ⟨hd,hfe⟩ := fe (by rcases hw with rfl | rfl <;> simp) he
    refine ⟨w, plain f, completed f, ⟨plain_diff hd, hL⟩, hd, hA.pos, ?_, hw, hfe⟩
    intro s hσ
    rw [conductorScale, ← scale_eq]
    exact plain_complete hσ
  rcases hfr with he | he
  · exact hm (-1) (.inr rfl) (by simpa using he)
  · exact hm 1 (.inl rfl) (by simpa using he)

theorem level_le_of_small_completion [E.IsElliptic] (hA : A.StrongAt N)
    (hp : ∀ p : Nat.Primes, primePolynomial E p = A.poly p)
    (h : ∃ M ≤ U, HasLevel E M) : N ≤ U := by
  obtain ⟨M,hu,hm⟩ := h
  rwa [(strongAt_hasLevel hA hp).unique hm]

theorem hasLevel_dvd_rawSize {m : Model} [(curve m).IsElliptic]
    (hs : rawSemistable m = true) (hA : A.StrongAt N)
    (hp : ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p)
    (h : HasLevel (curve m) M) : M ∣ rawSize m := by
  rw [h.unique (strongAt_hasLevel hA hp)]
  exact (profile_of_strongAt hA hp).dvd_of_rawSemistable hs

end EffectiveBSD.GoodEuler
