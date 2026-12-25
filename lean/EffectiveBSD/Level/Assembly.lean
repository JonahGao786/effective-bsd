/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.Level.Exponents
import OAI.NumberTheory.RankCircuits.XL.Modularity
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveGalois
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.WeightedProof

/-!
# A computably bounded Fricke level

The upstream proof of the q-expansion Galois theorem discharges the
Galois input. Each StrongAt witness obeys the local bound. Matching the
local polynomials with the curve then gives the global level bound.
-/

namespace EffectiveBSD.Level

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open XL.Classic RationalPoints GoodEuler

theorem qGalois : QGalois := by
  let _ : Weighted := Weighted.assemblyStep
  exact MCurve.assemblyStepQGalois

variable {m : Model} {N : ℕ} {A : Atlas}

theorem exponent_bound (hA : A.StrongAt N) (p : Nat.Primes) :
    N.factorization p.val ≤ localCap p.val := by
  let _ : QGalois := qGalois
  exact factorization_le hA p

theorem level_dvd_eleven [(curve m).IsElliptic] (hA : A.StrongAt N)
    (hp : ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p) :
    N ∣ rawSize m ^ 11 := by
  let _ : QGalois := qGalois
  exact (profile_of_strongAt hA hp).dvd_pow_of_depth (by decide)
    (fun p _ _ => factorization_le_eleven hA p)

theorem level_dvd [(curve m).IsElliptic] (hA : A.StrongAt N)
    (hp : ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p) :
    N ∣ levelCap m :=
  divides_levelCap (profile_of_strongAt hA hp) (exponent_bound hA)

theorem level_le [(curve m).IsElliptic] (hA : A.StrongAt N)
    (hp : ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p) :
    N ≤ levelCap m :=
  Nat.le_of_dvd (levelCap_pos m) (level_dvd hA hp)

/-- From the exact unbounded-level modularity statement to an explicit
primitive recursive level bound for the original input model. -/
theorem boundedModularity (hmod : XL.Modularity) (he : (curve m).IsElliptic) :
    ∃ A : Atlas, ∃ N : ℕ, A.StrongAt N ∧ N ≤ levelCap m ∧
      ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p := by
  obtain ⟨A, ⟨N, hN⟩, hp⟩ := hmod (curve m) he
  let _ := he
  exact ⟨A, N, hN, level_le (m := m) hN hp, hp⟩

end EffectiveBSD.Level
