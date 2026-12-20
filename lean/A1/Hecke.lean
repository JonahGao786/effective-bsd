/-
Adapted for Lean 4.34.1 from Deicyde/diophantine-z-q at
498e451f0c602c018d511593813d702197048412, Apache-2.0, see LICENSE.
ZInQKernel sources: Contrib/HeckeFE/Basic.
Modified imports and scope. Only declarations for the CM L-series are included.
-/
import A1.Multiplicative
import Mathlib.NumberTheory.SumTwoSquares

open Complex Real Set Filter Asymptotics HurwitzZeta

namespace ZInQ.Contrib.HeckeFE
/-! ### `HeckePrimePowSplit` (node B2c) -/

theorem isUnit_of_norm_one {c : GaussianInt} (h : c.norm = 1) : IsUnit c :=
  (Zsqrtd.norm_eq_one_iff' (by norm_num) c).mp h

/-- An element of prime norm is a Gaussian prime. -/
theorem prime_of_norm_prime {x : GaussianInt} {p : ℕ} (hp : p.Prime) (hx : x.norm = p) :
    Prime x := by
  have hirr : Irreducible x := by
    refine ⟨fun hu => ?_, fun y z hyz => ?_⟩
    · have := (Zsqrtd.norm_eq_one_iff' (by norm_num) x).mpr hu
      rw [hx] at this; exact hp.one_lt.ne' (by exact_mod_cast this)
    · have h := congrArg Zsqrtd.norm hyz
      rw [Zsqrtd.norm_mul, hx] at h
      have hy0 := GaussianInt.norm_nonneg y
      have hz0 := GaussianInt.norm_nonneg z
      have h' : (y.norm.toNat) * (z.norm.toNat) = p := by
        have : ((y.norm.toNat * z.norm.toNat : ℕ) : ℤ) = p := by
          push_cast; rw [Int.toNat_of_nonneg hy0, Int.toNat_of_nonneg hz0]; exact h.symm
        exact_mod_cast this
      rw [← h'] at hp
      rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨_, h1⟩
      · right; apply isUnit_of_norm_one; omega
      · left; apply isUnit_of_norm_one; omega
  exact hirr.prime

/-- `ψ_d(p) = p` for `p ≡ 1 (mod 4)`, `p ∤ d`. -/
theorem psi_split_prime {d p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (hpd : ¬ p ∣ d) :
    psi d ((p : ℤ), 0) = (p : ℂ) := by
  have hJ : jacobiSym ((p : ℤ) ^ 2 + 0 ^ 2) d = 1 := by
    rw [zero_pow two_ne_zero, add_zero]
    apply jacobiSym.sq_one'
    rw [Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hpd
  have hu : unitOf (((p : ℤ) : ZMod 4), ((0 : ℤ) : ZMod 4)) = 1 := by
    have h1 : ((p : ℤ) : ZMod 4) = 1 := by
      rw [Int.cast_natCast, ← ZMod.natCast_mod, hp1]; rfl
    rw [h1]; simp [unitOf]
  simp only [psi, hJ, hu, gz]
  push_cast; ring

open Classical in
/-- `Σ_{β ∈ A_{n}} f(zβ) = Σ_{γ ∈ A_{pn}, z ∣ γ} f(γ)` for `N z = p`. -/
theorem sum_mul_bij {z : ℤ × ℤ} {p n : ℕ} (hz : z.1 ^ 2 + z.2 ^ 2 = p) (hp : 0 < p)
    (f : ℤ × ℤ → ℂ) :
    ∑ β ∈ normFiber n, f (gmul z β) =
      ∑ γ ∈ (normFiber (p * n)).filter (fun γ => toG z ∣ toG γ), f γ := by
  have hz0 : toG z ≠ 0 := by
    intro h; have := congrArg Zsqrtd.norm h; rw [norm_toG, hz] at this; simp at this; omega
  refine Finset.sum_nbij' (fun β => gmul z β) (fun γ => ((toG γ / toG z).re, (toG γ / toG z).im))
    ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    rw [Finset.mem_filter]
    refine ⟨gmul_mem_normFiber (mem_normFiber.mpr hz) hβ, ⟨toG β, by rw [toG_gmul]⟩⟩
  · intro γ hγ
    rw [Finset.mem_filter] at hγ
    obtain ⟨hγn, hdvd⟩ := hγ
    have hq : toG z * (toG γ / toG z) = toG γ := EuclideanDomain.mul_div_cancel' hz0 hdvd
    rw [mem_normFiber]
    have h := congrArg Zsqrtd.norm hq
    rw [Zsqrtd.norm_mul, norm_toG, norm_toG, hz, mem_normFiber.mp hγn] at h
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
    have h2 : (toG γ / toG z).norm = n := by
      push_cast at h; exact mul_left_cancel₀ hp0 h
    rw [← h2, Zsqrtd.norm_def]; ring
  · intro β _
    apply toG_injective
    show toG ((toG (gmul z β) / toG z).re, (toG (gmul z β) / toG z).im) = toG β
    rw [toG_surj, toG_gmul, mul_div_cancel_left₀ _ hz0]
  · intro γ hγ
    rw [Finset.mem_filter] at hγ
    apply toG_injective
    rw [toG_gmul, toG_surj, EuclideanDomain.mul_div_cancel' hz0 hγ.2]
  · intro β _; rfl

theorem unit_mem_unitsZ {c : GaussianInt} (hcn : c.norm = 1) : (c.re, c.im) ∈ unitsZ := by
  have h1 : c.re ^ 2 + c.im ^ 2 = 1 := by
    have := Zsqrtd.norm_def c
    rw [hcn] at this
    linear_combination -this
  rcases norm_eq_one_cases (c := (c.re, c.im)) h1 with h | h | h | h <;> rw [h] <;> simp [unitsZ]

theorem norm_unitsZ {e : ℤ × ℤ} (he : e ∈ unitsZ) : (toG e).norm = 1 := by
  rw [norm_toG]; exact (unitsZ_props he).2.2.2

theorem psi_gmul_unit (d : ℕ) {e : ℤ × ℤ} (he : e ∈ unitsZ) (z : ℤ × ℤ) :
    psi d (gmul e z) = psi d z := by
  obtain ⟨h1, h2, h3, h4⟩ := psi_units d
  simp only [unitsZ, Finset.mem_insert, Finset.mem_singleton] at he
  rw [psi_mul]
  rcases he with rfl | rfl | rfl | rfl <;> simp [h1, h2, h3, h4]

section Split

variable {p : ℕ} {a b : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (hab : a ^ 2 + b ^ 2 = p)
include hp hp1 hab

theorem split_ne : a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  have hsq : ∀ c : ℕ, c ^ 2 ≠ p := by
    intro c hc
    have hdvd : c ∣ p := ⟨c, by rw [← hc]; ring⟩
    rcases hp.eq_one_or_self_of_dvd c hdvd with h | h
    · subst h; rw [one_pow] at hc; exact hp.one_lt.ne' hc.symm
    · subst h
      have : c * c = c * 1 := by nlinarith
      have := Nat.eq_of_mul_eq_mul_left hp.pos this
      exact hp.one_lt.ne' this
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; exact hsq b (by simpa using hab)
  · subst h; exact hsq a (by simpa using hab)
  · subst h; omega

/-- `π = a + bi`. -/
def piZ (a b : ℕ) : ℤ × ℤ := ((a : ℤ), (b : ℤ))

omit hp hp1 in
theorem norm_piZ : (piZ a b).1 ^ 2 + (piZ a b).2 ^ 2 = p := by
  simp only [piZ]; exact_mod_cast hab

omit hp hp1 in
theorem norm_conj_piZ : (conjZ (piZ a b)).1 ^ 2 + (conjZ (piZ a b)).2 ^ 2 = p := by
  simp only [piZ, conjZ, neg_sq]; exact_mod_cast hab

/-- `π̄` does not divide `π` (they are not associate). -/
theorem not_conj_dvd : ¬ toG (conjZ (piZ a b)) ∣ toG (piZ a b) := by
  rintro ⟨c, hc⟩
  obtain ⟨ha0, hb0, hab'⟩ := split_ne hp hp1 hab
  have hcn : c.norm = 1 := by
    have h := congrArg Zsqrtd.norm hc
    rw [Zsqrtd.norm_mul, norm_toG, norm_toG, norm_piZ hab, norm_conj_piZ hab] at h
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact ((mul_right_eq_self₀.mp h.symm).resolve_right hp0)
  have hcU := unit_mem_unitsZ hcn
  have hre := congrArg Zsqrtd.re hc
  have him := congrArg Zsqrtd.im hc
  simp only [toG, piZ, conjZ, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre him
  simp only [unitsZ, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hcU
  rcases hcU with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hre him <;>
    simp at hre him <;> omega

omit hp1 in
theorem prime_piZ : Prime (toG (piZ a b)) :=
  prime_of_norm_prime hp (by rw [norm_toG]; exact norm_piZ hab)

omit hp1 in
theorem prime_conj_piZ : Prime (toG (conjZ (piZ a b))) :=
  prime_of_norm_prime hp (by rw [norm_toG]; exact norm_conj_piZ hab)

omit hp hp1 in
theorem p_eq_mul : (p : GaussianInt) = toG (piZ a b) * toG (conjZ (piZ a b)) := by
  rw [toG_conjZ, ← Zsqrtd.norm_eq_mul_conj, norm_toG, norm_piZ hab]; simp

/-- Every `γ` with `p ∣ N γ` is divisible by `π` or `π̄`; by both iff `p ∣ γ`. -/
theorem split_dvd {γ : GaussianInt} (hγ : (p : ℤ) ∣ γ.norm) :
    (toG (piZ a b) ∣ γ ∨ toG (conjZ (piZ a b)) ∣ γ) ∧
      (toG (piZ a b) ∣ γ ∧ toG (conjZ (piZ a b)) ∣ γ ↔ (p : GaussianInt) ∣ γ) := by
  have hπ := prime_piZ hp hab
  have hπ' := prime_conj_piZ hp hab
  have hP := p_eq_mul hab
  refine ⟨?_, ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩⟩
  · have h1 : toG (piZ a b) ∣ γ * star γ := by
      rw [← Zsqrtd.norm_eq_mul_conj]
      obtain ⟨k, hk⟩ := hγ
      rw [hk]; push_cast
      exact dvd_mul_of_dvd_left (hP ▸ dvd_mul_right _ _) _
    rcases hπ.dvd_or_dvd h1 with h | h
    · exact Or.inl h
    · right
      have := map_dvd (starRingEnd GaussianInt) h
      simpa [toG_conjZ, starRingEnd_apply, star_star] using this
  · obtain ⟨g1, hg1⟩ := h1
    have : toG (conjZ (piZ a b)) ∣ toG (piZ a b) * g1 := hg1 ▸ h2
    rcases hπ'.dvd_or_dvd this with h | h
    · exact absurd h (not_conj_dvd hp hp1 hab)
    · obtain ⟨g2, hg2⟩ := h
      exact ⟨g2, by rw [hg1, hg2, hP]; ring⟩
  · exact ⟨dvd_trans ⟨_, hP⟩ h, dvd_trans ⟨_, by rw [hP, mul_comm]⟩ h⟩

open Classical in
/-- `A_p = U·π ⊔ U·π̄`, as a sum. -/
theorem sum_normFiber_prime (f : ℤ × ℤ → ℂ) :
    ∑ x ∈ normFiber p, f x = ∑ e ∈ unitsZ, f (gmul e (piZ a b)) +
      ∑ e ∈ unitsZ, f (gmul e (conjZ (piZ a b))) := by
  have hπ0 : toG (piZ a b) ≠ 0 := (prime_piZ hp hab).ne_zero
  have hπ'0 : toG (conjZ (piZ a b)) ≠ 0 := (prime_conj_piZ hp hab).ne_zero
  have hP := p_eq_mul hab
  have hinj : ∀ z : ℤ × ℤ, toG z ≠ 0 → Set.InjOn (fun e => gmul e z) (unitsZ : Set (ℤ × ℤ)) :=
    fun z hz e1 _ e2 _ h => toG_injective (mul_right_cancel₀ hz (by
      have := congrArg toG h; simpa [toG_gmul] using this))
  have hset : normFiber p = unitsZ.image (fun e => gmul e (piZ a b)) ∪
      unitsZ.image (fun e => gmul e (conjZ (piZ a b))) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, mem_normFiber]
    constructor
    · intro hx
      have hX : (toG x).norm = p := by rw [norm_toG]; exact hx
      have hXp : Prime (toG x) := prime_of_norm_prime hp hX
      have hXdvd : toG x ∣ toG (piZ a b) * toG (conjZ (piZ a b)) := by
        rw [← hP]
        exact ⟨star (toG x), by rw [← Zsqrtd.norm_eq_mul_conj, hX]; simp⟩
      have key : ∀ z : ℤ × ℤ, (toG z).norm = p → toG x ∣ toG z →
          ∃ e ∈ unitsZ, gmul e z = x := by
        intro z hz ⟨c, hc⟩
        have hcn : c.norm = 1 := by
          have h := congrArg Zsqrtd.norm hc
          rw [Zsqrtd.norm_mul, hz, hX] at h
          have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
          exact (mul_right_eq_self₀.mp h.symm).resolve_right hp0
        have hcU := unit_mem_unitsZ hcn
        have hcc : c * star c = 1 := by rw [← Zsqrtd.norm_eq_mul_conj, hcn]; simp
        refine ⟨conjZ (c.re, c.im), (unitsZ_props hcU).2.1, toG_injective ?_⟩
        rw [toG_gmul, toG_conjZ, toG_surj, hc]
        calc star c * (toG x * c) = toG x * (c * star c) := by ring
          _ = toG x := by rw [hcc, mul_one]
      rcases hXp.dvd_or_dvd hXdvd with h | h
      · exact Or.inl (key _ (by rw [norm_toG]; exact norm_piZ hab) h)
      · exact Or.inr (key _ (by rw [norm_toG]; exact norm_conj_piZ hab) h)
    · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · rw [← norm_toG, toG_gmul, Zsqrtd.norm_mul, norm_unitsZ he, one_mul, norm_toG,
          norm_piZ hab]
      · rw [← norm_toG, toG_gmul, Zsqrtd.norm_mul, norm_unitsZ he, one_mul, norm_toG,
          norm_conj_piZ hab]
  have hdisj : Disjoint (unitsZ.image (fun e => gmul e (piZ a b)))
      (unitsZ.image (fun e => gmul e (conjZ (piZ a b)))) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    obtain ⟨e1, he1, rfl⟩ := hx1
    obtain ⟨e2, he2, h2⟩ := hx2
    apply not_conj_dvd hp hp1 hab
    have h := congrArg toG h2
    rw [toG_gmul, toG_gmul] at h
    refine ⟨toG e2 * toG (conjZ e1), ?_⟩
    have hee := (unitsZ_props he1).1
    calc toG (piZ a b) = (toG e1 * toG (conjZ e1)) * toG (piZ a b) := by rw [hee, one_mul]
      _ = toG (conjZ e1) * (toG e1 * toG (piZ a b)) := by ring
      _ = toG (conjZ e1) * (toG e2 * toG (conjZ (piZ a b))) := by rw [h]
      _ = _ := by ring
  rw [hset, Finset.sum_union hdisj, Finset.sum_image (hinj _ hπ0), Finset.sum_image (hinj _ hπ'0)]

end Split

theorem card_unitsZ : unitsZ.card = 4 := by decide

open Classical in
/-- **`HeckePrimePowSplit d` holds for every `d`** (the Hecke relation at split primes). -/
theorem heckePrimePowSplit (d : ℕ) : HeckePrimePowSplit d := by
  intro p hp hp1 hpd k
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hpos : 0 < p := hp.pos
  -- the sum over `A_p`
  have hsplit : ∑ x ∈ normFiber p, psi d x = 4 * psi d (piZ a b) + 4 * psi d (conjZ (piZ a b)) := by
    rw [sum_normFiber_prime hp hp1 hab,
      Finset.sum_congr rfl fun e he => psi_gmul_unit d he (piZ a b),
      Finset.sum_congr rfl fun e he => psi_gmul_unit d he (conjZ (piZ a b)),
      Finset.sum_const, Finset.sum_const, card_unitsZ]
    simp
  -- multiplying by `π` and `π̄`
  have he1 : p * p ^ (k + 1) = p ^ (k + 2) := by ring
  have he2 : p ^ 2 * p ^ k = p ^ (k + 2) := by ring
  have hbij1 := sum_mul_bij (n := p ^ (k + 1)) (norm_piZ hab) hpos (psi d)
  have hbij2 := sum_mul_bij (n := p ^ (k + 1)) (norm_conj_piZ hab) hpos (psi d)
  rw [he1] at hbij1 hbij2
  have hpz : ((p : ℤ), (0 : ℤ)).1 ^ 2 + ((p : ℤ), (0 : ℤ)).2 ^ 2 = ((p ^ 2 : ℕ) : ℤ) := by
    push_cast; ring
  have hbij3 := sum_mul_bij (n := p ^ k) hpz (by positivity) (psi d)
  rw [he2] at hbij3
  have htoGp : toG ((p : ℤ), 0) = (p : GaussianInt) := by
    ext <;> simp [toG]
  -- inclusion–exclusion over `A_{p^{k+2}}`
  have hincl : (∑ γ ∈ (normFiber (p ^ (k + 2))).filter (fun γ => toG (piZ a b) ∣ toG γ), psi d γ) +
      (∑ γ ∈ (normFiber (p ^ (k + 2))).filter
        (fun γ => toG (conjZ (piZ a b)) ∣ toG γ), psi d γ) =
      (∑ γ ∈ normFiber (p ^ (k + 2)), psi d γ) +
      ∑ γ ∈ (normFiber (p ^ (k + 2))).filter (fun γ => toG ((p : ℤ), 0) ∣ toG γ), psi d γ := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have hN : (p : ℤ) ∣ (toG γ).norm := by
      rw [norm_toG, mem_normFiber.mp hγ]; push_cast
      exact dvd_pow_self _ (by omega)
    obtain ⟨hor, hand⟩ := split_dvd hp hp1 hab hN
    rw [htoGp]
    by_cases h1 : toG (piZ a b) ∣ toG γ <;> by_cases h2 : toG (conjZ (piZ a b)) ∣ toG γ
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hand.mp ⟨h1, h2⟩)]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (hand.mpr h).2)]
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 (hand.mpr h).1)]; ring
    · exact absurd hor (by tauto)
  have hpsi_p : ∀ δ : ℤ × ℤ, psi d (gmul ((p : ℤ), 0) δ) = p * psi d δ := fun δ => by
    rw [psi_mul, psi_split_prime hp hp1 hpd]
  -- assemble
  have key : (∑ x ∈ normFiber p, psi d x) * (∑ β ∈ normFiber (p ^ (k + 1)), psi d β) =
      4 * ((∑ γ ∈ normFiber (p ^ (k + 2)), psi d γ) + p * ∑ δ ∈ normFiber (p ^ k), psi d δ) := by
    have hA : ∀ z : ℤ × ℤ, psi d z * (∑ β ∈ normFiber (p ^ (k + 1)), psi d β) =
        ∑ β ∈ normFiber (p ^ (k + 1)), psi d (gmul z β) := fun z => by
      rw [Finset.mul_sum]; simp_rw [psi_mul]
    have hB : ∑ δ ∈ normFiber (p ^ k), psi d (gmul ((p : ℤ), 0) δ) =
        p * ∑ δ ∈ normFiber (p ^ k), psi d δ := by
      simp_rw [hpsi_p]; rw [Finset.mul_sum]
    rw [hsplit]
    have := hA (piZ a b)
    have := hA (conjZ (piZ a b))
    linear_combination 4 * hA (piZ a b) + 4 * hA (conjZ (piZ a b)) + 4 * hbij1 + 4 * hbij2 +
      4 * hincl - 4 * hbij3 + 4 * hB
  rw [heckeCoeff_eq_sum_psi, heckeCoeff_eq_sum_psi, heckeCoeff_eq_sum_psi, heckeCoeff_eq_sum_psi]
  linear_combination (-(1 : ℂ) / 16) * key

/-- **Final form**: the two literature Props from Gauss's point count on `y² = x³ − x` alone. -/
theorem literature_hecke_fe_of_gaussPointCount (h1 : GaussPointCount) :
    HeckeContinuation5 ∧ ZInQ.Literature.FunctionalEquation5 :=
  literature_hecke_fe_of_split_gaussPointCount (fun d _ _ => heckePrimePowSplit d) h1

/-- **The Euler product of `L(ψ_d, s)`**, for odd squarefree `d`. -/
theorem heckeEuler_of_odd {d : ℕ} (hd : Odd d) (hsq : Squarefree d) : HeckeEuler d :=
  heckeEuler_of_mult_primePow hd hsq (heckeMult d)
    (heckePrimePow_of_split hd hsq (heckePrimePowSplit d))

/-- **Deuring's identity `L(C_d, s) = L(ψ_d, s)` from Gauss's point count**, for squarefree
`d ≡ 1 (mod 4)`. -/
theorem deuringCd_of_gaussPointCount {d : ℕ} (hd4 : d % 4 = 1) (hsq : Squarefree d)
    (h1 : GaussPointCount) : DeuringCd d :=
  deuringCd_of_heckeEuler_gaussSplit (Nat.odd_iff.mpr (by omega)) hsq
    (heckeEuler_of_odd (Nat.odd_iff.mpr (by omega)) hsq)
    (gaussSplit_of_one hd4 hsq (gaussSplit_one_of_pointCount h1))

end ZInQ.Contrib.HeckeFE
