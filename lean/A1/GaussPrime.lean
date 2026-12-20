/-
Adapted for Lean 4.34.1 from Deicyde/diophantine-z-q at
498e451f0c602c018d511593813d702197048412, Apache-2.0, see LICENSE.
ZInQKernel sources: Contrib/HeckeFE/Basic.
Modified imports and scope. Only declarations for the CM L-series are included.
-/
import A1.GaussQuadratic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Complex Real Set Filter Asymptotics HurwitzZeta

namespace ZInQ.Contrib.HeckeFE
/-! ### `OddGauss p` for odd primes `p` (node C2'') -/

section OddGaussPrime

variable {p : ℕ} [hpp : Fact p.Prime]

/-- The quadratic character of `𝔽_p` with complex values. -/
noncomputable abbrev chiC (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- The Gauss sum `g = Σ_t χ(t) e(t/p)`. -/
noncomputable abbrev gP (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (chiC p) ZMod.stdAddChar

theorem chiC_isQuadratic : (chiC p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

theorem chiC_ne_one (hp2 : p ≠ 2) : chiC p ≠ 1 := by
  exact (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr
    (quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp2))

/-- `Σ_t χ(t) e(tm/p) = χ(m) g` for every `m` (including `m = 0`). -/
theorem sum_chi_psi_mul (hp2 : p ≠ 2) (m : ZMod p) :
    ∑ t : ZMod p, chiC p t * ZMod.stdAddChar (t * m) = chiC p m * gP p := by
  by_cases hm : m = 0
  · subst hm
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, MulChar.map_zero, zero_mul]
    exact MulChar.sum_eq_zero_of_ne_one (chiC_ne_one hp2)
  · have hu : IsUnit m := isUnit_iff_ne_zero.mpr hm
    have h := gaussSum_mulShift_eq (chiC p) ZMod.stdAddChar hu.unit
    rw [chiC_isQuadratic.inv] at h
    simp only [IsUnit.unit_spec] at h
    rw [← h, gaussSum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [AddChar.mulShift_apply, mul_comm m t]

theorem chiC_sq_of_ne_zero {t : ZMod p} (ht : t ≠ 0) : chiC p t ^ 2 = 1 := by
  have := quadraticChar_sq_one ht
  simp only [chiC, MulChar.ringHomComp_apply, eq_intCast]
  exact_mod_cast this

/-- `Σ_x e(tx²/p) = χ(t) g` for `t ≠ 0`. -/
theorem sum_psi_sq (hp2 : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ∑ x : ZMod p, ZMod.stdAddChar (t * x ^ 2) = chiC p t * gP p := by
  classical
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h1 : ∑ x : ZMod p, ZMod.stdAddChar (t * x ^ 2) =
      ∑ y : ZMod p, ((quadraticChar (ZMod p) y + 1 : ℤ) : ℂ) * ZMod.stdAddChar (t * y) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x : ZMod p => x ^ 2)
      (fun x => ZMod.stdAddChar (t * x ^ 2))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => ZMod.stdAddChar (t * y)) (fun x hx => by
      rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul,
      ← quadraticChar_card_sqrts hc y, Set.toFinset_ofPred]
    push_cast; rfl
  rw [h1]
  simp only [Int.cast_add, Int.cast_one, add_mul, one_mul, Finset.sum_add_distrib]
  have h2 : ∑ y : ZMod p, ZMod.stdAddChar (t * y) = 0 := by
    have := AddChar.sum_mulShift (R := ZMod p) t (ZMod.isPrimitive_stdAddChar p)
    simp only [ht, ↓reduceIte, Nat.cast_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun y _ => by rw [mul_comm]
  rw [h2, add_zero, ← sum_chi_psi_mul hp2 t]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [chiC, MulChar.ringHomComp_apply, eq_intCast]
  rw [mul_comm t y]

/-- Completing the square: `Σ_x e((tx² + nx)/p) = e(−n²/(4t)/p) Σ_x e(tx²/p)` for `t ≠ 0`. -/
theorem sum_psi_complete_sq (hp2 : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) (n : ZMod p) :
    ∑ x : ZMod p, ZMod.stdAddChar (t * x ^ 2 + n * x) =
      ZMod.stdAddChar (-(n ^ 2 / (4 * t))) * ∑ x : ZMod p, ZMod.stdAddChar (t * x ^ 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℕ) ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp.out Nat.prime_two).mp this)
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  set c : ZMod p := n / (2 * t)
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.subRight c)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Equiv.subRight_apply, c]
  field_simp
  ring

theorem chiC_zero : chiC p 0 = 0 := MulChar.map_zero _

theorem chiC_inv_eq {w : ZMod p} : chiC p w⁻¹ = chiC p w := by
  by_cases hw : w = 0
  · simp [hw]
  · have h1 : chiC p w⁻¹ * chiC p w = 1 := by rw [← map_mul, inv_mul_cancel₀ hw, map_one]
    have h2 := chiC_sq_of_ne_zero hw
    calc chiC p w⁻¹ = chiC p w⁻¹ * (chiC p w) ^ 2 := by rw [h2, mul_one]
      _ = (chiC p w⁻¹ * chiC p w) * chiC p w := by ring
      _ = chiC p w := by rw [h1, one_mul]

theorem gP_sq (hp2 : p ≠ 2) : gP p ^ 2 = chiC p (-1) * p := by
  have h : gP p ^ 2 = chiC p (-1) * Fintype.card (ZMod p) :=
    gaussSum_sq (chiC_ne_one hp2) chiC_isQuadratic (ZMod.isPrimitive_stdAddChar p)
  rwa [ZMod.card] at h

theorem gP_ne_zero (hp2 : p ≠ 2) : gP p ≠ 0 := by
  intro h
  have hsq := gP_sq hp2
  rw [h, zero_pow two_ne_zero] at hsq
  have hm1 : chiC p (-1) ^ 2 = 1 := chiC_sq_of_ne_zero (neg_ne_zero.mpr one_ne_zero)
  have : chiC p (-1) * (p : ℂ) ≠ 0 := by
    refine mul_ne_zero (fun h0 => ?_) (Nat.cast_ne_zero.mpr hpp.out.ne_zero)
    rw [h0] at hm1; norm_num at hm1
  exact this hsq.symm

/-- **The two-dimensional quadratic Gauss sum over `𝔽_p`.** -/
theorem gauss2D (hp2 : p ≠ 2) (n1 n2 : ZMod p) :
    ∑ x : ZMod p, ∑ y : ZMod p, chiC p (x ^ 2 + y ^ 2) * ZMod.stdAddChar (x * n1 + y * n2) =
      p * chiC p (n1 ^ 2 + n2 ^ 2) := by
  have hg : gP p ≠ 0 := gP_ne_zero hp2
  have hχ : ∀ m : ZMod p, chiC p m =
      (gP p)⁻¹ * ∑ t : ZMod p, chiC p t * ZMod.stdAddChar (t * m) := fun m => by
    rw [sum_chi_psi_mul hp2 m]; field_simp
  -- expand and separate the variables
  have hexp : ∑ x : ZMod p, ∑ y : ZMod p, chiC p (x ^ 2 + y ^ 2) *
      ZMod.stdAddChar (x * n1 + y * n2) =
      (gP p)⁻¹ * ∑ t : ZMod p, chiC p t *
        ((∑ x : ZMod p, ZMod.stdAddChar (t * x ^ 2 + n1 * x)) *
          (∑ y : ZMod p, ZMod.stdAddChar (t * y ^ 2 + n2 * y))) := by
    calc _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ t : ZMod p, (gP p)⁻¹ * (chiC p t *
          (ZMod.stdAddChar (t * x ^ 2 + n1 * x) * ZMod.stdAddChar (t * y ^ 2 + n2 * y))) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hχ, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          have : ZMod.stdAddChar (t * (x ^ 2 + y ^ 2)) * ZMod.stdAddChar (x * n1 + y * n2) =
              ZMod.stdAddChar (t * x ^ 2 + n1 * x) * ZMod.stdAddChar (t * y ^ 2 + n2 * y) := by
            rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
          linear_combination ((gP p)⁻¹ * chiC p t) * this
      _ = ∑ t : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p, (gP p)⁻¹ * (chiC p t *
          (ZMod.stdAddChar (t * x ^ 2 + n1 * x) * ZMod.stdAddChar (t * y ^ 2 + n2 * y))) :=
          (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_mul_sum]
          simp only [Finset.mul_sum]
  -- evaluate the inner sums
  have hin : ∀ t : ZMod p, chiC p t * ((∑ x : ZMod p, ZMod.stdAddChar (t * x ^ 2 + n1 * x)) *
      (∑ y : ZMod p, ZMod.stdAddChar (t * y ^ 2 + n2 * y))) =
      gP p ^ 2 * (chiC p t * ZMod.stdAddChar (-((n1 ^ 2 + n2 ^ 2) / (4 * t)))) := fun t => by
    by_cases ht : t = 0
    · simp [ht]
    · rw [sum_psi_complete_sq hp2 ht, sum_psi_complete_sq hp2 ht, sum_psi_sq hp2 ht]
      have hsq : chiC p t ^ 2 = 1 := chiC_sq_of_ne_zero ht
      have hadd : ZMod.stdAddChar (-(n1 ^ 2 / (4 * t))) * ZMod.stdAddChar (-(n2 ^ 2 / (4 * t))) =
          (ZMod.stdAddChar (-((n1 ^ 2 + n2 ^ 2) / (4 * t))) : ℂ) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      linear_combination (gP p ^ 2 * chiC p t * ZMod.stdAddChar (-(n1 ^ 2 / (4 * t))) *
          ZMod.stdAddChar (-(n2 ^ 2 / (4 * t)))) * hsq + (gP p ^ 2 * chiC p t) * hadd
  -- the substitution `u = −1/(4t)`
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℕ) ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp.out Nat.prime_two).mp this)
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hχ4 : chiC p 4 = 1 := by
    rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, map_pow]; exact chiC_sq_of_ne_zero h2
  let φ : ZMod p ≃ ZMod p :=
    { toFun := fun u => -(4 * u)⁻¹
      invFun := fun u => -(4 * u)⁻¹
      left_inv := fun u => by
        simp only
        by_cases hu : u = 0
        · simp [hu]
        · field_simp
      right_inv := fun u => by
        simp only
        by_cases hu : u = 0
        · simp [hu]
        · field_simp }
  have hsub : ∑ t : ZMod p, chiC p t * ZMod.stdAddChar (-((n1 ^ 2 + n2 ^ 2) / (4 * t))) =
      chiC p (-1) * (chiC p (n1 ^ 2 + n2 ^ 2) * gP p) := by
    rw [← sum_chi_psi_mul hp2 (n1 ^ 2 + n2 ^ 2), Finset.mul_sum, ← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u = 0
    · simp [φ, hu]
    · have e1 : (φ u : ZMod p) = -(4 * u)⁻¹ := rfl
      have e2 : -((n1 ^ 2 + n2 ^ 2) / (4 * φ u)) = u * (n1 ^ 2 + n2 ^ 2) := by
        rw [e1]; field_simp
      rw [e2, e1, show -(4 * u)⁻¹ = (-1) * (4 * u)⁻¹ by ring, map_mul, chiC_inv_eq, map_mul, hχ4,
        one_mul]
      ring
  rw [hexp]
  simp_rw [hin]
  rw [← Finset.mul_sum, hsub]
  have hm1 : chiC p (-1) ^ 2 = 1 := chiC_sq_of_ne_zero (neg_ne_zero.mpr one_ne_zero)
  have hsq := gP_sq hp2
  have : (gP p)⁻¹ * (gP p ^ 2 * (chiC p (-1) * (chiC p (n1 ^ 2 + n2 ^ 2) * gP p))) =
      chiC p (-1) * gP p ^ 2 * chiC p (n1 ^ 2 + n2 ^ 2) := by
    field_simp
  rw [this, hsq]
  linear_combination (p * chiC p (n1 ^ 2 + n2 ^ 2)) * hm1

theorem jacobiSym_eq_chiC (m : ℤ) : (jacobiSym m p : ℂ) = chiC p (m : ZMod p) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  simp [chiC, MulChar.ringHomComp_apply]

/-- **`OddGauss p` for every odd prime `p`.** -/
theorem oddGauss_prime (hp2 : p ≠ 2) : OddGauss p := by
  intro ν
  set f : Fin p × Fin p → ZMod p × ZMod p := fun b => (((b.1 : ℕ) : ZMod p), ((b.2 : ℕ) : ZMod p))
  have hinj : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [f, Prod.mk.injEq] at h
    have h1 := congrArg ZMod.val h.1
    have h2 := congrArg ZMod.val h.2
    rw [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt a'.2] at h1
    rw [ZMod.val_natCast_of_lt b.2, ZMod.val_natCast_of_lt b'.2] at h2
    rw [Fin.ext h1, Fin.ext h2]
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp [Fintype.card_prod, ZMod.card]⟩
  have hR : chiC p ((ν.1 ^ 2 + ν.2 ^ 2 : ℤ) : ZMod p) =
      chiC p ((ν.1 : ZMod p) ^ 2 + (ν.2 : ZMod p) ^ 2) := by push_cast; rfl
  rw [oddSum, jacobiSym_eq_chiC, hR, ← gauss2D hp2, ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective f hbij _ _ fun b => ?_
  simp only [f]
  rw [jacobiSym_eq_chiC]
  congr 1
  · push_cast; rfl
  · rw [show (2 * π * I * (((b.1 : ℕ) : ℂ) * ν.1 + ((b.2 : ℕ) : ℂ) * ν.2) / p : ℂ) =
        2 * π * I * ((((b.1 : ℕ) * ν.1 + (b.2 : ℕ) * ν.2 : ℤ)) : ℂ) / p by push_cast; ring,
      ← ZMod.stdAddChar_coe]
    push_cast; rfl

end OddGaussPrime

/-- **Final form**: the two literature Props from `HeckeEuler` (the Euler product of `L(ψ_d, s)`,
a statement about `ℤ[i]`) and Gauss's theorem for the single curve `y² = x³ − x`
(`GaussSplit 1`). The Fourier side (`OddGauss`) is fully proved. -/
theorem literature_hecke_fe_of_heckeEuler_gaussSplit
    (hE : ∀ d : ℕ, d % 8 = 5 → Squarefree d → HeckeEuler d) (h1 : GaussSplit 1) :
    HeckeContinuation5 ∧ ZInQ.Literature.FunctionalEquation5 :=
  literature_hecke_fe_final hE h1 fun p hp hp2 => by
    have : Fact p.Prime := ⟨hp⟩
    exact oddGauss_prime hp2

/-- **`GaussSplit 1` as a pure point count** (no L-function): for primes `p ≡ 1 (mod 4)`,
`p − #{(x, y) ∈ 𝔽_p² : y² = x³ − x} = ¼ Σ_{a² + b² = p} u(a + bi)(a + bi)`. -/
def GaussPointCount : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    (p : ℂ) - (Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} : ℂ) =
      (1 / 4) * ∑ q ∈ normFiber p, unitOf ((q.1 : ZMod 4), (q.2 : ZMod 4)) * gz 0 0 q

theorem gaussSplit_one_of_pointCount (h : GaussPointCount) : GaussSplit 1 := by
  intro p hp hp4 _
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h21 : ¬ p ∣ 2 * 1 := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact hp.one_lt.ne' (Nat.dvd_one.mp h)
  rw [cdCoeff_eq_LFunction odd_one squarefree_one hp.ne_zero,
    ZInQ.Literature.LFunction_cd_apply_prime_eq_sub_card odd_one squarefree_one p h21]
  have hc := h p hp hp4
  simp only [Nat.cast_one, one_pow, one_mul]
  push_cast
  rw [hc, heckeCoeff]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [jacobiSym.one_right]; push_cast; ring

/-- **Final form, with Gauss's theorem as a point count.** -/
theorem literature_hecke_fe_of_heckeEuler_gaussPointCount
    (hE : ∀ d : ℕ, d % 8 = 5 → Squarefree d → HeckeEuler d) (h1 : GaussPointCount) :
    HeckeContinuation5 ∧ ZInQ.Literature.FunctionalEquation5 :=
  literature_hecke_fe_of_heckeEuler_gaussSplit hE (gaussSplit_one_of_pointCount h1)

end ZInQ.Contrib.HeckeFE
