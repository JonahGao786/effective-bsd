/-
Adapted for Lean 4.34.1 from Deicyde/diophantine-z-q at
498e451f0c602c018d511593813d702197048412, Apache-2.0, see LICENSE.
ZInQKernel sources: Contrib/HeckeFE/Basic.
Modified imports and scope. Only declarations for the CM L-series are included.
-/
import A1.Dual

open Complex Real Set Filter Asymptotics HurwitzZeta

namespace ZInQ.Contrib.HeckeFE
/-! ### `DeuringCd` at the primes `p ≢ 1 (mod 4)` (node B4) -/

/-- `Σ_x ((x³ − d²x)/p) = 0` for `p ≡ 3 (mod 4)` (the involution `x ↦ −x`). -/
theorem sum_quadraticChar_cd_eq_zero {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (d : ℕ) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) ^ 2 * x) = 0 := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hc, ZMod.card]; exact ZMod.χ₄_nat_three_mod_four hp
  set S := ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) ^ 2 * x)
  have h : S = -S := by
    calc S = ∑ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 - (d : ZMod p) ^ 2 * (-x)) :=
          (Fintype.sum_equiv (Equiv.neg _) _ _ (fun x => rfl)).symm
      _ = ∑ x : ZMod p, quadraticChar (ZMod p) (-1) *
            quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) ^ 2 * x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← map_mul]; congr 1; ring
      _ = -S := by rw [hneg]; simp [S]
  linarith

/-- `#{(x, y) ∈ 𝔽_p² : y² = x³ − d²x} = p` for `p ≡ 3 (mod 4)`. -/
theorem card_cd_affine_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (d : ℕ) :
    Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - (d : ZMod p) ^ 2 * xy.1} = p := by
  classical
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfib : ((Finset.univ.filter fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = xy.1 ^ 3 - (d : ZMod p) ^ 2 * xy.1).card : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) ^ 2 * x) + 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← quadraticChar_card_sqrts hc, Set.toFinset_ofPred, Finset.card_filter]
    push_cast; rfl
  have h2 : ((Finset.univ.filter fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = xy.1 ^ 3 - (d : ZMod p) ^ 2 * xy.1).card : ℤ) = p := by
    rw [hfib, Finset.sum_add_distrib, sum_quadraticChar_cd_eq_zero hp d]
    simp [ZMod.card]
  exact_mod_cast h2

theorem cdCoeff_eq_LFunction {d : ℕ} (hd : Odd d) (hsq : Squarefree d) {n : ℕ} (hn : n ≠ 0) :
    ZInQ.Literature.cdCoeff d n = (ZInQ.shortCurve (-(d : ℚ) ^ 2)).LFunction n := by
  rw [ZInQ.Literature.LFunction_cd_apply hd hsq hn]
  simp only [ZInQ.Literature.cdCoeff, hn, ↓reduceIte]

/-- `a_p(C_d) = 0` for `p ≡ 3 (mod 4)`, `p ∤ d`. -/
theorem cdCoeff_prime_of_mod_four_eq_three {d p : ℕ} (hd : Odd d) (hsq : Squarefree d)
    [hpp : Fact p.Prime] (hp : p % 4 = 3) (hpd : ¬ p ∣ d) : ZInQ.Literature.cdCoeff d p = 0 := by
  have h2d : ¬ p ∣ 2 * d := by
    intro h
    rcases (Nat.Prime.dvd_mul hpp.out).mp h with h | h
    · have := Nat.le_of_dvd two_pos h; omega
    · exact hpd h
  rw [cdCoeff_eq_LFunction hd hsq hpp.out.ne_zero,
    ZInQ.Literature.LFunction_cd_apply_prime_eq_sub_card hd hsq p h2d,
    card_cd_affine_of_mod_four_eq_three hp d, sub_self]

theorem normFiber_eq_empty_of_mod_four_eq_three {n : ℕ} (hn : n % 4 = 3) : normFiber n = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
  have h := congrArg (Int.cast : ℤ → ZMod 4) (mem_normFiber.mp hq)
  push_cast at h
  have h3 : (n : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod, hn]; rfl
  rw [h3] at h
  have key : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by decide
  exact key _ _ h

/-- **`DeuringCd` at a prime `p ≡ 3 (mod 4)`**, `p ∤ d`: both coefficients vanish. -/
theorem deuring_prime_of_mod_four_eq_three {d p : ℕ} (hd : Odd d) (hsq : Squarefree d)
    [Fact p.Prime] (hp : p % 4 = 3) (hpd : ¬ p ∣ d) :
    ((ZInQ.Literature.cdCoeff d p : ℤ) : ℂ) = heckeCoeff d p := by
  rw [cdCoeff_prime_of_mod_four_eq_three hd hsq hp hpd, heckeCoeff,
    normFiber_eq_empty_of_mod_four_eq_three hp]
  simp

/-- **`DeuringCd` at a prime `p ∣ d`**: both coefficients vanish. -/
theorem deuring_prime_of_dvd {d p : ℕ} (hd : Odd d) (hsq : Squarefree d) [hpp : Fact p.Prime]
    (hpd : p ∣ d) : ((ZInQ.Literature.cdCoeff d p : ℤ) : ℂ) = heckeCoeff d p := by
  have hd0 : NeZero d := ⟨by rintro rfl; simp at hd⟩
  rw [cdCoeff_eq_LFunction hd hsq hpp.out.ne_zero,
    ZInQ.Literature.LFunction_cd_apply_prime_of_dvd hd hsq p (dvd_mul_of_dvd_right hpd 2),
    heckeCoeff, Int.cast_zero]
  symm
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q hq => ?_)
  rw [mem_normFiber.mp hq]
  have hJ : jacobiSym (p : ℤ) d = 0 := by
    rw [jacobiSym.eq_zero_iff_not_coprime]
    intro h
    have h1 : (p : ℤ).gcd d = p := by
      rw [Int.gcd_natCast_natCast]; exact Nat.gcd_eq_left hpd
    rw [h1] at h
    exact hpp.out.one_lt.ne' h
  simp [hJ]

/-- **`DeuringCd` at `p = 2`**: both coefficients vanish (`(1+i) ∣ α` when `N α = 2`). -/
theorem deuring_two {d : ℕ} (hd : Odd d) (hsq : Squarefree d) :
    ((ZInQ.Literature.cdCoeff d 2 : ℤ) : ℂ) = heckeCoeff d 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [cdCoeff_eq_LFunction hd hsq two_ne_zero,
    ZInQ.Literature.LFunction_cd_apply_prime_of_dvd hd hsq 2 (dvd_mul_right 2 d), heckeCoeff,
    Int.cast_zero]
  symm
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q hq => ?_)
  have h := congrArg (Int.cast : ℤ → ZMod 4) (mem_normFiber.mp hq)
  push_cast at h
  have hc : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 = 2 →
      ¬ ((a, b) = (1, 0) ∨ (a, b) = (3, 2)) ∧ ¬ ((a, b) = (3, 0) ∨ (a, b) = (1, 2)) ∧
      ¬ ((a, b) = (0, 3) ∨ (a, b) = (2, 1)) ∧ ¬ ((a, b) = (0, 1) ∨ (a, b) = (2, 3)) := by decide
  have key : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 = 2 → unitOf (a, b) = 0 := by
    intro a b hab
    obtain ⟨h1, h2, h3, h4⟩ := hc a b hab
    simp only [unitOf, h1, h2, h3, h4, ite_false]
  rw [key _ _ h]; simp

/-! ### `DeuringCd` from the Euler product of `L(ψ_d, s)` and the split primes -/

/-- The Euler polynomial of `L(ψ_d, s)` at `p`: `1 − heckeCoeff(p) T + p T²` (`1` at `p ∣ 2d`). -/
noncomputable def heckeEulerPoly (d p : ℕ) : Polynomial ℂ :=
  if p ∣ 2 * d then 1
  else 1 - Polynomial.C (heckeCoeff d p) * Polynomial.X + Polynomial.C (p : ℂ) * Polynomial.X ^ 2

/-- **Euler product of the Hecke L-function** (node B2, a statement about `ℤ[i]` only):
`heckeCoeff d n = Π_{p^k ∥ n} [T^k] (1 / heckeEulerPoly d p)`. -/
def HeckeEuler (d : ℕ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → heckeCoeff d n = n.factorization.prod fun p k =>
    PowerSeries.coeff k (PowerSeries.invOfUnit ((heckeEulerPoly d p : Polynomial ℂ) :
      PowerSeries ℂ) 1)

theorem map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (φ : PowerSeries R) (h : PowerSeries.constantCoeff φ = 1) :
    PowerSeries.map f (PowerSeries.invOfUnit φ 1) =
      PowerSeries.invOfUnit (PowerSeries.map f φ) 1 := by
  have h1 : φ * PowerSeries.invOfUnit φ 1 = 1 := PowerSeries.mul_invOfUnit _ _ (by simp [h])
  have h1' : PowerSeries.map f (PowerSeries.invOfUnit φ 1) * PowerSeries.map f φ = 1 := by
    rw [← map_mul, mul_comm, h1, map_one]
  have h2 : PowerSeries.map f φ * PowerSeries.invOfUnit (PowerSeries.map f φ) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h, map_one, Units.val_one])
  exact left_inv_eq_right_inv h1' h2

/-- The coefficient of `L(C_d, s)` at a good prime in the form of `cdEulerPoly`. -/
theorem cdCoeff_prime_eq {d p : ℕ} (hd : Odd d) (hsq : Squarefree d) [hpp : Fact p.Prime]
    (hp : ¬ p ∣ 2 * d) :
    ZInQ.Literature.cdCoeff d p =
      (p : ℤ) + 1 - Nat.card (ZInQ.Literature.cdModel (ZMod p) d).toAffine.Point := by
  rw [cdCoeff_eq_LFunction hd hsq hpp.out.ne_zero,
    ZInQ.Literature.LFunction_cd_apply_prime hd hsq p]
  simp only [hp, ↓reduceIte, ZInQ.Literature.cdModel_eq_shortCurve]

/-- **`DeuringCd` from the Euler product and the primes.** If `heckeCoeff d` has the Euler
product `HeckeEuler d` and agrees with `a_p(C_d)` at every prime, then `DeuringCd d`. -/
theorem deuringCd_of_heckeEuler {d : ℕ} (hd : Odd d) (hsq : Squarefree d) (hE : HeckeEuler d)
    (hP : ∀ p : ℕ, p.Prime → ((ZInQ.Literature.cdCoeff d p : ℤ) : ℂ) = heckeCoeff d p) :
    DeuringCd d := by
  intro n hn
  rw [hE n hn, ZInQ.Literature.cdCoeff]
  simp only [hn, ↓reduceIte]
  rw [Finsupp.prod, Int.cast_prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  have : Fact p.Prime := ⟨hpp⟩
  have hc0 : PowerSeries.constantCoeff
      ((ZInQ.Literature.cdEulerPoly d p : Polynomial ℤ) : PowerSeries ℤ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      ZInQ.Literature.cdEulerPoly_coeff_zero]
  have hpoly : heckeEulerPoly d p = (ZInQ.Literature.cdEulerPoly d p).map (Int.castRingHom ℂ) := by
    unfold heckeEulerPoly ZInQ.Literature.cdEulerPoly
    split_ifs with h
    · simp
    · rw [← hP p hpp, cdCoeff_prime_eq hd hsq h]
      simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]
  rw [hpoly, Polynomial.polynomial_map_coe, ← map_invOfUnit_one _ _ hc0, PowerSeries.coeff_map]
  rfl

/-- **Gauss's theorem at the split primes** (node B3): `a_p(C_d) = heckeCoeff d p` for primes
`p ≡ 1 (mod 4)`, `p ∤ d`; that is, `a_p = (p/d)(π + π̄)` with `π ≡ 1 (mod 2+2i)`, `ππ̄ = p`. -/
def GaussSplit (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ p ∣ d →
    ((ZInQ.Literature.cdCoeff d p : ℤ) : ℂ) = heckeCoeff d p

/-- **`DeuringCd` from the Euler product of `L(ψ_d, s)` and Gauss's theorem at split primes**
(the other primes are `deuring_prime_of_mod_four_eq_three`, `deuring_prime_of_dvd`,
`deuring_two`). -/
theorem deuringCd_of_heckeEuler_gaussSplit {d : ℕ} (hd : Odd d) (hsq : Squarefree d)
    (hE : HeckeEuler d) (hS : GaussSplit d) : DeuringCd d := by
  refine deuringCd_of_heckeEuler hd hsq hE fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  by_cases hpd : p ∣ d
  · exact deuring_prime_of_dvd hd hsq hpd
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact deuring_two hd hsq
  have : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp hodd; omega
  rcases this with h1 | h3
  · exact hS p hp h1 hpd
  · exact deuring_prime_of_mod_four_eq_three hd hsq h3 hpd

/-- **The two literature Props from two statements about `ℤ[i]` and `𝔽_p`, plus `CdFourier`.** -/
theorem literature_hecke_fe_of_euler_gauss_fourier
    (hE : ∀ d : ℕ, d % 8 = 5 → Squarefree d → HeckeEuler d)
    (hS : ∀ d : ℕ, d % 8 = 5 → Squarefree d → GaussSplit d)
    (hFo : ∀ d : ℕ, d % 8 = 5 → Squarefree d → CdFourier d) :
    (∀ d : ℕ, d % 8 = 5 → Squarefree d →
      ∃ F : ℂ → ℂ, ZInQ.Literature.IsLContinuation (ZInQ.shortCurve (-(d : ℚ) ^ 2)) F) ∧
    ZInQ.Literature.FunctionalEquation5 := by
  have hD : ∀ d : ℕ, d % 8 = 5 → Squarefree d → DeuringCd d := fun d h5 hsq =>
    deuringCd_of_heckeEuler_gaussSplit (Nat.odd_iff.mpr (by omega)) hsq (hE d h5 hsq) (hS d h5 hsq)
  exact ⟨heckeContinuation5_of_deuring hD, functionalEquation5_of_deuring_fourier' hD hFo⟩

/-- `HeckeContinuation` restricted to the case the headline uses. -/
def HeckeContinuation5 : Prop :=
  ∀ d : ℕ, d % 8 = 5 → Squarefree d →
    ∃ F : ℂ → ℂ, ZInQ.Literature.IsLContinuation (ZInQ.shortCurve (-(d : ℚ) ^ 2)) F

theorem heckeContinuation5_of_literature
    (hE : ∀ d : ℕ, d % 8 = 5 → Squarefree d → HeckeEuler d)
    (hS : ∀ d : ℕ, d % 8 = 5 → Squarefree d → GaussSplit d) : HeckeContinuation5 :=
  heckeContinuation5_of_deuring fun d h5 hsq =>
    deuringCd_of_heckeEuler_gaussSplit (Nat.odd_iff.mpr (by omega)) hsq (hE d h5 hsq) (hS d h5 hsq)

/-! ### The Hecke character `ψ_d` is completely multiplicative (node B1) -/

/-- `unitOf` with values in `ℤ[i]` (decidable equality). -/
def unitG (t : ZMod 4 × ZMod 4) : GaussianInt :=
  if t = (1, 0) ∨ t = (3, 2) then 1
  else if t = (3, 0) ∨ t = (1, 2) then -1
  else if t = (0, 3) ∨ t = (2, 1) then ⟨0, 1⟩
  else if t = (0, 1) ∨ t = (2, 3) then ⟨0, -1⟩
  else 0

theorem unitOf_eq_unitG (t : ZMod 4 × ZMod 4) : unitOf t = ((unitG t : GaussianInt) : ℂ) := by
  unfold unitOf unitG
  split_ifs <;> simp [GaussianInt.toComplex_def']

/-- Multiplicativity of the unit normalization on `(ℤ[i]/4)`: a finite check. -/
theorem unitG_mul : ∀ a b c e : ZMod 4,
    unitG (a * c - b * e, a * e + b * c) = unitG (a, b) * unitG (c, e) := by
  decide

/-- Gaussian multiplication on `ℤ²`. -/
def gmul (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- The Hecke character `ψ_d(α) = (N(α)/d) u(α) α` on `ℤ[i] = ℤ²`. -/
noncomputable def psi (d : ℕ) (p : ℤ × ℤ) : ℂ :=
  (jacobiSym (p.1 ^ 2 + p.2 ^ 2) d : ℂ) * unitOf ((p.1 : ZMod 4), (p.2 : ZMod 4)) * gz 0 0 p

/-- **`ψ_d` is completely multiplicative.** -/
theorem psi_mul (d : ℕ) (p q : ℤ × ℤ) : psi d (gmul p q) = psi d p * psi d q := by
  have hN : (gmul p q).1 ^ 2 + (gmul p q).2 ^ 2 = (p.1 ^ 2 + p.2 ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by
    simp only [gmul]; ring
  have hU : unitOf (((gmul p q).1 : ZMod 4), ((gmul p q).2 : ZMod 4)) =
      unitOf ((p.1 : ZMod 4), (p.2 : ZMod 4)) * unitOf ((q.1 : ZMod 4), (q.2 : ZMod 4)) := by
    rw [unitOf_eq_unitG, unitOf_eq_unitG, unitOf_eq_unitG, ← map_mul, ← unitG_mul]
    simp only [gmul]; push_cast; rfl
  have hz : gz 0 0 (gmul p q) = gz 0 0 p * gz 0 0 q := by
    simp only [gz, gmul]; push_cast; ring_nf; rw [I_sq]; ring
  rw [psi, psi, psi, hN, jacobiSym.mul_left, hU, hz]
  push_cast
  ring

/-- `heckeCoeff d n = ¼ Σ_{N(α) = n} ψ_d(α)`. -/
theorem heckeCoeff_eq_sum_psi (d n : ℕ) :
    heckeCoeff d n = (1 / 4) * ∑ p ∈ normFiber n, psi d p := rfl

/-- `ψ_d(ε) = 1` for the four units `ε ∈ {±1, ±i}`; so `ψ_d(εα) = ψ_d(α)` and `ψ_d` is a
function of the ideal `(α)`. -/
theorem psi_units (d : ℕ) :
    psi d (1, 0) = 1 ∧ psi d (-1, 0) = 1 ∧ psi d (0, 1) = 1 ∧ psi d (0, -1) = 1 := by
  have hc : unitOf ((1 : ZMod 4), (0 : ZMod 4)) = 1 ∧ unitOf ((-1 : ZMod 4), (0 : ZMod 4)) = -1 ∧
      unitOf ((0 : ZMod 4), (1 : ZMod 4)) = -I ∧ unitOf ((0 : ZMod 4), (-1 : ZMod 4)) = I := by
    simp only [unitOf_eq_unitG]
    have h : unitG (1, 0) = 1 ∧ unitG (-1, 0) = -1 ∧ unitG (0, 1) = ⟨0, -1⟩ ∧
        unitG (0, -1) = ⟨0, 1⟩ := by decide
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
    simp [GaussianInt.toComplex_def']
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [psi, gz] <;> push_cast <;>
    simp [h1, h2, h3, h4, jacobiSym.one_left]

theorem psi_unit_mul (d : ℕ) (p : ℤ × ℤ) :
    psi d (gmul (0, 1) p) = psi d p ∧ psi d (gmul (-1, 0) p) = psi d p := by
  obtain ⟨-, h2, h3, -⟩ := psi_units d
  exact ⟨by rw [psi_mul, h3, one_mul], by rw [psi_mul, h2, one_mul]⟩

end ZInQ.Contrib.HeckeFE
