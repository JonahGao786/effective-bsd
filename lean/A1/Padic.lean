/-
Adapted from Deicyde/diophantine-z-q, ZInQKernel/RouteK/Rank/LFunctionCd.lean
and ZInQKernel/Contrib/HeckeAll/LocalCd.lean, at
498e451f0c602c018d511593813d702197048412, Apache-2.0, see LICENSE.
Direct specialization over the p-adic integers for the prime-indexed Euler product.
-/
import A1.EvenLocal

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open ZInQ ZInQ.Literature ZInQ.Contrib.HeckeAll

namespace EffectiveBSD.CM.PadicModel

def residuePrime (v : ℕ) : ℕ := v

variable (v : ℕ) [hvPrime : Fact v.Prime]

local instance residue_prime_fact : Fact (residuePrime v).Prime := hvPrime

local notation "Rv" => ℤ_[v]

theorem maximalIdeal_eq_span :
    IsLocalRing.maximalIdeal Rv = Ideal.span {((residuePrime v : ℕ) : Rv)} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp PadicInt.irreducible_p

theorem intCast_mem_maximalIdeal_pow_iff (n : ℤ) (k : ℕ) :
    (n : Rv) ∈ IsLocalRing.maximalIdeal _ ^ k ↔ (residuePrime v : ℤ) ^ k ∣ n := by
  rw [maximalIdeal_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact PadicInt.pow_p_dvd_int_iff k n

theorem natCast_mem_maximalIdeal_iff (n : ℕ) :
    (n : Rv) ∈ IsLocalRing.maximalIdeal _ ↔ residuePrime v ∣ n := by
  have := intCast_mem_maximalIdeal_pow_iff v n 1
  simp only [pow_one, Int.cast_natCast] at this
  rw [this]; exact Int.natCast_dvd_natCast


noncomputable abbrev residueEquiv :
    IsLocalRing.ResidueField Rv ≃+* ZMod (residuePrime v) := PadicInt.residueField

theorem natCard_residueField :
    Nat.card (IsLocalRing.ResidueField Rv) = residuePrime v := by
  rw [Nat.card_congr (residueEquiv v).toEquiv, Nat.card_zmod]

noncomputable abbrev cdLocal (d : ℕ) : WeierstrassCurve (ℚ_[v]) :=
  (shortCurve (-(d : ℚ) ^ 2)).baseChange (ℚ_[v])

theorem cdLocal_eq (d : ℕ) : cdLocal v d = cdModel (ℚ_[v]) d := by
  rw [cdLocal, ← cdModel_eq_shortCurve]; exact cdModel_map d _

theorem cdModel_baseChange (d : ℕ) :
    (cdModel (Rv) d)⁄(ℚ_[v]) = cdLocal v d := by
  rw [cdLocal_eq]; exact cdModel_map d _

theorem cdLocal_Δ_eq (d : ℕ) :
    (cdLocal v d).Δ = algebraMap (Rv) (ℚ_[v])
      (((2 * d : ℕ) : Rv) ^ 6) := by
  rw [← cdModel_baseChange, baseChange, map_Δ, cdModel_Δ]

theorem cdLocal_c₄_eq (d : ℕ) :
    (cdLocal v d).c₄ = algebraMap (Rv) (ℚ_[v])
      ((48 * d ^ 2 : ℕ) : Rv) := by
  rw [← cdModel_baseChange, baseChange, map_c₄, cdModel_c₄]

theorem cdLocal_Δ_ne_zero {d : ℕ} (hd : d ≠ 0) : (cdLocal v d).Δ ≠ 0 := by
  rw [cdLocal_eq, cdModel_Δ, ← map_natCast (algebraMap ℚ (ℚ_[v]))]
  exact pow_ne_zero _ ((map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (by omega)))

/-- Good reduction at `v ∤ 2d`. -/
theorem hasGoodReduction_cdLocal {d : ℕ} (hp : ¬ residuePrime v ∣ 2 * d) :
    HasGoodReduction (Rv) (cdLocal v d) := by
  have hm : ((2 * d : ℕ) : Rv) ^ 6 ∉
      IsLocalRing.maximalIdeal (Rv) := fun h =>
    hp ((natCast_mem_maximalIdeal_iff v _).mp ((Ideal.IsPrime.mem_of_pow_mem inferInstance 6 h)))
  have hmin : IsMinimal (Rv) (cdLocal v d) := by
    rw [← cdModel_baseChange]
    apply isMinimal_baseChange_of_notMem
    rw [cdModel_Δ]
    exact fun h => hm (Ideal.pow_le_self (by norm_num) h)
  refine (hasGoodReduction_iff _ _).mpr ⟨hmin, ?_⟩
  rw [cdLocal_Δ_eq, valuation_of_algebraMap, intValuation_eq_one_iff]
  exact hm

theorem reduction_cdLocal (d : ℕ) [IsMinimal (Rv) (cdLocal v d)] :
    (cdLocal v d).reduction (Rv) =
      cdModel (IsLocalRing.ResidueField (Rv)) d := by
  have hI : integralModel (Rv) (cdLocal v d) =
      cdModel (Rv) d := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective _ (ℚ_[v]))
    change (integralModel _ (cdLocal v d))⁄(ℚ_[v]) = (cdModel _ d)⁄_
    rw [baseChange_integralModel_eq, cdModel_baseChange]
  rw [reduction, hI, cdModel_map]

theorem natCard_point_reduction_cdLocal {d : ℕ} (hp : ¬ residuePrime v ∣ 2 * d)
    [IsMinimal (Rv) (cdLocal v d)] :
    Nat.card ((cdLocal v d).reduction (Rv)).toAffine.Point =
      Nat.card (shortCurve (-(d : ZMod (residuePrime v)) ^ 2)).toAffine.Point := by
  rw [reduction_cdLocal]
  have hE : (cdModel (IsLocalRing.ResidueField (Rv)) d).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    rw [cdModel_Δ, ← map_natCast (IsLocalRing.residue _), ← map_pow, Ne,
      IsLocalRing.residue_eq_zero_iff]
    exact fun h => hp ((natCast_mem_maximalIdeal_iff v _).mp
      ((Ideal.IsPrime.mem_of_pow_mem inferInstance 6 h)))
  rw [← natCard_point_map_ringEquiv _ (residueEquiv v), cdModel_map, cdModel_eq_shortCurve]

open Polynomial in
/-- **The local polynomial of `C_d` at a good prime** `v ∤ 2d`, `p = residuePrime v`:
`1 − a_p T + p T²` with `a_p = p + 1 − #C_d(𝔽_p)`. -/
theorem localPolynomial_cdLocal_of_not_dvd {d : ℕ} (hp : ¬ residuePrime v ∣ 2 * d) :
    (cdLocal v d).localPolynomial (Rv) =
      1 - C ((residuePrime v : ℤ) + 1 -
        Nat.card (shortCurve (-(d : ZMod (residuePrime v)) ^ 2)).toAffine.Point) * X +
      C (residuePrime v : ℤ) * X ^ 2 := by
  have := hasGoodReduction_cdLocal v hp
  rw [localPolynomial_of_hasGoodReduction, natCard_residueField,
    natCard_point_reduction_cdLocal v hp]

theorem mem_maximalIdeal_iff_dvd (x : Rv) :
    x ∈ IsLocalRing.maximalIdeal Rv ↔ ((residuePrime v : ℕ) : Rv) ∣ x := by
  rw [maximalIdeal_eq_span, Ideal.mem_span_singleton]

/-- The `c₄` of an integral model over `ℤ₂`: if `a₁ ∈ 𝔪` then `16 ∣ c₄`, and otherwise `c₄ ∉ 𝔪`. -/
theorem c₄_two_adic (hv : residuePrime v = 2) (W : WeierstrassCurve Rv) :
    (∃ X : Rv, W.c₄ = 16 * X) ∨ W.c₄ ∉ IsLocalRing.maximalIdeal Rv := by
  have hm := mem_maximalIdeal_iff_dvd v
  rw [hv] at hm
  by_cases ha : W.a₁ ∈ IsLocalRing.maximalIdeal Rv
  · obtain ⟨t, ht⟩ := (hm _).mp ha
    left
    refine ⟨(t ^ 2 + W.a₂) ^ 2 - 3 * (W.a₄ + t * W.a₃), ?_⟩
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ht]
    push_cast; ring
  · right
    intro hc
    apply ha
    have hY : W.a₁ ^ 4 = W.c₄ - 2 * (4 * W.a₁ ^ 2 * W.a₂ + 8 * W.a₂ ^ 2 - 24 * W.a₄
        - 12 * W.a₁ * W.a₃) := by
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    have h4 : W.a₁ ^ 4 ∈ IsLocalRing.maximalIdeal Rv := by
      rw [hY]
      refine Ideal.sub_mem _ hc ((hm _).mpr ?_)
      exact ⟨4 * W.a₁ ^ 2 * W.a₂ + 8 * W.a₂ ^ 2 - 24 * W.a₄ - 12 * W.a₁ * W.a₃, by push_cast; ring⟩
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance 4 h4


theorem two_ne_zero_Rv : (2 : Rv) ≠ 0 := two_ne_zero

/-- **Minimality of `y² = x³ − d² x` at `2` for even squarefree `d`.** -/
theorem isMinimal_cdLocal_two {e : ℕ} (hv : residuePrime v = 2) (he : Odd e) :
    IsMinimal Rv (cdLocal v (2 * e)) := by
  rw [← cdModel_baseChange]
  apply isMinimal_baseChange_of_c₄
  intro r hr W' heq
  have hm := mem_maximalIdeal_iff_dvd v
  rw [hv] at hm
  have h3 : ((3 * e ^ 2 : ℕ) : Rv) ∉ IsLocalRing.maximalIdeal Rv := by
    rw [natCast_mem_maximalIdeal_iff, hv]
    intro h
    have : Odd (3 * e ^ 2) := (by decide : Odd 3).mul (he.pow)
    exact (Nat.not_even_iff_odd.mpr this) (even_iff_two_dvd.mpr h)
  have h16 : (16 : Rv) ≠ 0 := by
    have : (16 : Rv) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ (two_ne_zero_Rv v)
  have h4 : (4 : Rv) ≠ 0 := by
    have : (4 : Rv) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ (two_ne_zero_Rv v)
  obtain ⟨s, rfl⟩ := (hm r).mp hr
  rw [cdModel_c₄] at heq
  push_cast at heq
  -- `12 e² = s⁴ c₄'`
  have h12 : (12 : Rv) * (e : Rv) ^ 2 = s ^ 4 * W'.c₄ := by
    apply mul_left_cancel₀ h16
    linear_combination heq
  apply h3
  rcases c₄_two_adic v hv W' with ⟨X, hX⟩ | hc
  · rw [hX] at h12
    have : ((3 * e ^ 2 : ℕ) : Rv) = 2 * (2 * s ^ 4 * X) := by
      apply mul_left_cancel₀ h4
      push_cast
      linear_combination h12
    exact (hm _).mpr ⟨_, this⟩
  · have hs : s ∈ IsLocalRing.maximalIdeal Rv := by
      have hmem : s ^ 4 * W'.c₄ ∈ IsLocalRing.maximalIdeal Rv := by
        rw [← h12]
        exact (hm _).mpr ⟨6 * (e : Rv) ^ 2, by push_cast; ring⟩
      rcases Ideal.IsPrime.mem_or_mem inferInstance hmem with h | h
      · exact Ideal.IsPrime.mem_of_pow_mem inferInstance 4 h
      · exact absurd h hc
    obtain ⟨s', rfl⟩ := (hm s).mp hs
    have : ((3 * e ^ 2 : ℕ) : Rv) = 2 * (2 * s' ^ 4 * W'.c₄) := by
      apply mul_left_cancel₀ h4
      push_cast
      linear_combination h12
    exact (hm _).mpr ⟨_, this⟩

/-- **The model `y² = x³ − d² x` is minimal at every place**, for squarefree `d`. -/
theorem isMinimal_cdLocal' {d : ℕ} (hsq : Squarefree d) : IsMinimal Rv (cdLocal v d) := by
  by_cases h2 : residuePrime v = 2 ∧ 2 ∣ d
  · obtain ⟨hv, e, rfl⟩ := h2
    have he : Odd e := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨f, rfl⟩
      have := hsq 2 ⟨f, by ring⟩
      exact absurd (Nat.isUnit_iff.mp this) (by norm_num)
    exact isMinimal_cdLocal_two v hv he
  · rw [← cdModel_baseChange]
    apply isMinimal_baseChange_of_notMem
    rw [cdModel_Δ, ← Nat.cast_pow, ← Int.cast_natCast, intCast_mem_maximalIdeal_pow_iff]
    intro h
    have hp : (residuePrime v).Prime := hvPrime.out
    have h' : (residuePrime v ^ 2) ^ 6 ∣ (2 * d) ^ 6 := by
      rw [← pow_mul]; exact_mod_cast h
    rw [Nat.pow_dvd_pow_iff (by norm_num)] at h'
    by_cases hv : residuePrime v = 2
    · have hd : ¬ 2 ∣ d := fun hd => h2 ⟨hv, hd⟩
      rw [hv] at h'
      obtain ⟨k, hk⟩ := h'
      exact hd ⟨k, by omega⟩
    · have hcop : Nat.Coprime (residuePrime v ^ 2) 2 :=
        Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp Nat.prime_two).mpr hv)
      have := hsq (residuePrime v) (by rw [← pow_two]; exact hcop.dvd_of_dvd_mul_left h')
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)

/-- Additive reduction at `v ∣ 2d`, for squarefree `d`. -/
theorem hasAdditiveReduction_cdLocal' {d : ℕ} (hsq : Squarefree d)
    (hp : residuePrime v ∣ 2 * d) : HasAdditiveReduction Rv (cdLocal v d) := by
  refine (hasAdditiveReduction_iff _ _).mpr ⟨isMinimal_cdLocal' v hsq, ?_, ?_⟩
  · rw [cdLocal_Δ_eq, valuation_of_algebraMap, intValuation_lt_one_iff_mem]
    exact Ideal.pow_mem_of_mem _ ((natCast_mem_maximalIdeal_iff v _).mpr hp) 6 (by norm_num)
  · rw [cdLocal_c₄_eq, valuation_of_algebraMap, intValuation_lt_one_iff_mem]
    exact (natCast_mem_maximalIdeal_iff v _).mpr (hp.trans ⟨24 * d, by ring⟩)

theorem localPolynomial_cdLocal_of_dvd' {d : ℕ} (hsq : Squarefree d)
    (hp : residuePrime v ∣ 2 * d) : (cdLocal v d).localPolynomial Rv = 1 := by
  have := hasAdditiveReduction_cdLocal' v hsq hp
  exact localPolynomial_of_hasAdditiveReduction _ (cdLocal_Δ_ne_zero v hsq.ne_zero)

theorem localPolynomial_cdLocal_eq' {d : ℕ} (hsq : Squarefree d) :
    (cdLocal v d).localPolynomial Rv = cdEulerPoly d (residuePrime v) := by
  unfold cdEulerPoly
  split_ifs with h
  · exact localPolynomial_cdLocal_of_dvd' v hsq h
  · exact localPolynomial_cdLocal_of_not_dvd v h


theorem localPolynomial_eq {d : ℕ} (hsq : Squarefree d) :
    ((shortCurve (-(d : ℚ) ^ 2)).baseChange ℚ_[v]).localPolynomial ℤ_[v] =
      cdEulerPoly d v :=
  localPolynomial_cdLocal_eq' v hsq

end EffectiveBSD.CM.PadicModel
