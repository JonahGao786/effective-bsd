/-
Adapted for Lean 4.34.1 from Deicyde/diophantine-z-q at
498e451f0c602c018d511593813d702197048412, Apache-2.0, see LICENSE.
ZInQKernel sources: Contrib/HeckeFE/Basic.
Modified imports and scope. Only declarations for the CM L-series are included.
-/
import A1.Recurrence

open Complex Real Set Filter Asymptotics HurwitzZeta

namespace ZInQ.Contrib.HeckeFE
/-- `ℤ²` as `ℤ[i]`. -/
def toG (q : ℤ × ℤ) : GaussianInt := ⟨q.1, q.2⟩

theorem norm_toG (q : ℤ × ℤ) : (toG q).norm = q.1 ^ 2 + q.2 ^ 2 := by
  simp [toG, Zsqrtd.norm_def]; ring

theorem toG_gmul (q r : ℤ × ℤ) : toG (gmul q r) = toG q * toG r := by
  ext <;> simp [toG, gmul, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

theorem toG_injective : Function.Injective toG := by
  intro x y h
  simp only [toG, Zsqrtd.mk.injEq] at h
  ext <;> simp [h.1, h.2]

theorem toG_surj (z : GaussianInt) : toG (z.re, z.im) = z := rfl

/-- Units of `ℤ[i]`: a norm-one element is `±1` or `±i`. -/
theorem norm_eq_one_cases {c : ℤ × ℤ} (h : c.1 ^ 2 + c.2 ^ 2 = 1) :
    c = (1, 0) ∨ c = (-1, 0) ∨ c = (0, 1) ∨ c = (0, -1) := by
  have h1 : c.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg c.2]
  have h2 : c.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg c.1]
  have hb1 : -1 ≤ c.1 ∧ c.1 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (c.1 + 1), sq_nonneg (c.1 - 1)]
  have hb2 : -1 ≤ c.2 ∧ c.2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (c.2 + 1), sq_nonneg (c.2 - 1)]
  obtain ⟨a, b⟩ := c
  simp only at h hb1 hb2 ⊢
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

/-- **Norm of `gcd(γ, m)`.** If `N γ = mn` with `m, n > 0` coprime, then `N(gcd(γ, m)) = m`. -/
theorem norm_gcd_eq {γ : GaussianInt} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    (hγ : γ.norm = (m * n : ℕ)) :
    (EuclideanDomain.gcd γ (m : GaussianInt)).norm = m := by
  set D := EuclideanDomain.gcd γ (m : GaussianInt)
  set E := EuclideanDomain.gcd γ (n : GaussianInt)
  have hnormdvd : ∀ {x y : GaussianInt}, x ∣ y → x.norm ∣ y.norm := fun {x y} ⟨c, hc⟩ =>
    ⟨c.norm, by rw [hc, Zsqrtd.norm_mul]⟩
  have hD1 : D.norm ∣ (m : ℤ) * m := by
    have := hnormdvd (EuclideanDomain.gcd_dvd_right γ (m : GaussianInt))
    rwa [Zsqrtd.norm_natCast] at this
  have hD2 : D.norm ∣ (m : ℤ) * n := by
    have := hnormdvd (EuclideanDomain.gcd_dvd_left γ (m : GaussianInt))
    rw [hγ] at this; exact_mod_cast this
  have hE1 : E.norm ∣ (n : ℤ) * n := by
    have := hnormdvd (EuclideanDomain.gcd_dvd_right γ (n : GaussianInt))
    rwa [Zsqrtd.norm_natCast] at this
  have hE2 : E.norm ∣ (m : ℤ) * n := by
    have := hnormdvd (EuclideanDomain.gcd_dvd_left γ (n : GaussianInt))
    rw [hγ] at this; exact_mod_cast this
  have hcop : Int.gcd (m : ℤ) n = 1 := by rw [Int.gcd_natCast_natCast]; exact hmn
  -- `N D ∣ m` and `N E ∣ n`
  have hcopZ : IsCoprime (m : ℤ) n := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hDm : D.norm ∣ (m : ℤ) :=
    ((hcopZ.mul_left hcopZ).of_isCoprime_of_dvd_left hD1).dvd_of_dvd_mul_right hD2
  have hEn : E.norm ∣ (n : ℤ) :=
    ((hcopZ.symm.mul_left hcopZ.symm).of_isCoprime_of_dvd_left hE1).dvd_of_dvd_mul_right
      (by rw [mul_comm]; exact hE2)
  -- `γ ∣ D E`
  have hγDE : γ ∣ D * E := by
    have hD := EuclideanDomain.gcd_eq_gcd_ab γ (m : GaussianInt)
    have hE := EuclideanDomain.gcd_eq_gcd_ab γ (n : GaussianInt)
    have hmn' : ((m : GaussianInt) * n) = γ * star γ := by
      rw [← Zsqrtd.norm_eq_mul_conj, hγ]; push_cast; ring
    refine ⟨EuclideanDomain.gcdA γ (m : GaussianInt) *
        (γ * EuclideanDomain.gcdA γ (n : GaussianInt) +
          (n : GaussianInt) * EuclideanDomain.gcdB γ (n : GaussianInt)) +
      (m : GaussianInt) * EuclideanDomain.gcdB γ (m : GaussianInt) *
        EuclideanDomain.gcdA γ (n : GaussianInt) +
      star γ * EuclideanDomain.gcdB γ (m : GaussianInt) *
        EuclideanDomain.gcdB γ (n : GaussianInt), ?_⟩
    rw [show D = _ from hD, show E = _ from hE]
    linear_combination (EuclideanDomain.gcdB γ (m : GaussianInt) *
      EuclideanDomain.gcdB γ (n : GaussianInt)) * hmn'
  have hmnDE : (m : ℤ) * n ∣ D.norm * E.norm := by
    have := hnormdvd hγDE
    rw [Zsqrtd.norm_mul, hγ] at this; exact_mod_cast this
  have hDpos : 0 ≤ D.norm := GaussianInt.norm_nonneg D
  have hEpos : 0 ≤ E.norm := GaussianInt.norm_nonneg E
  have hDle : D.norm ≤ m := Int.le_of_dvd (by exact_mod_cast hm) hDm
  have hEle : E.norm ≤ n := Int.le_of_dvd (by exact_mod_cast hn) hEn
  have hprod : D.norm * E.norm = m * n := by
    have h1 : D.norm * E.norm ∣ (m : ℤ) * n := mul_dvd_mul hDm hEn
    exact Int.dvd_antisymm (by positivity) (by positivity) h1 hmnDE
  by_contra hne
  have hlt : D.norm < m := lt_of_le_of_ne hDle hne
  have : D.norm * E.norm < (m : ℤ) * n := by
    calc D.norm * E.norm ≤ D.norm * n := mul_le_mul_of_nonneg_left hEle hDpos
      _ < m * n := mul_lt_mul_of_pos_right hlt (by exact_mod_cast hn)
  linarith

/-- The four units of `ℤ[i]` in `ℤ²`. -/
def unitsZ : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- Conjugation `(a, b) ↦ (a, −b)` (the inverse on units). -/
def conjZ (e : ℤ × ℤ) : ℤ × ℤ := (e.1, -e.2)

theorem unitsZ_props {e : ℤ × ℤ} (he : e ∈ unitsZ) :
    toG e * toG (conjZ e) = 1 ∧ conjZ e ∈ unitsZ ∧ conjZ (conjZ e) = e ∧
      e.1 ^ 2 + e.2 ^ 2 = 1 := by
  simp only [unitsZ, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, by decide, by simp [conjZ], by norm_num⟩ <;>
    ext <;> simp [toG, conjZ, Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem toG_conjZ (e : ℤ × ℤ) : toG (conjZ e) = star (toG e) := by
  ext <;> simp [toG, conjZ]

/-- **The fibre of `(α, β) ↦ αβ` over `γ` has four elements.** -/
theorem card_mul_fiber {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    {y : ℤ × ℤ} (hy : y ∈ normFiber (m * n)) :
    ((normFiber m ×ˢ normFiber n).filter fun x => gmul x.1 x.2 = y).card = 4 := by
  set Y := toG y
  have hY : Y.norm = (m * n : ℕ) := by rw [norm_toG]; exact mem_normFiber.mp hy
  set D := EuclideanDomain.gcd Y (m : GaussianInt)
  have hD : D.norm = m := norm_gcd_eq hm hn hmn hY
  have hD0 : D ≠ 0 := by
    intro h; rw [h] at hD; simp at hD; omega
  have hDY : D ∣ Y := EuclideanDomain.gcd_dvd_left _ _
  set Q := Y / D
  have hYDQ : D * Q = Y := EuclideanDomain.mul_div_cancel' hD0 hDY
  have hQ : Q.norm = n := by
    have := congrArg Zsqrtd.norm hYDQ
    rw [Zsqrtd.norm_mul, hY, hD] at this
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast at this
    exact mul_left_cancel₀ hm0 this
  set α0 : ℤ × ℤ := (D.re, D.im)
  set β0 : ℤ × ℤ := (Q.re, Q.im)
  have hα0 : toG α0 = D := rfl
  have hβ0 : toG β0 = Q := rfl
  set F := fun e : ℤ × ℤ => (gmul e α0, gmul (conjZ e) β0)
  have hfib : ((normFiber m ×ˢ normFiber n).filter fun x => gmul x.1 x.2 = y) = unitsZ.image F := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_product, mem_normFiber, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, hb⟩, hxy⟩
      set A := toG x.1
      set B := toG x.2
      have hA : A.norm = m := by rw [norm_toG]; exact ha
      have hAB : A * B = Y := by rw [← toG_gmul, hxy]
      have hAm : A ∣ (m : GaussianInt) := by
        refine ⟨star A, ?_⟩
        rw [← Zsqrtd.norm_eq_mul_conj, hA]; simp
      have hAD : A ∣ D := EuclideanDomain.dvd_gcd ⟨B, hAB.symm⟩ hAm
      obtain ⟨c, hc⟩ := hAD
      have hcn : c.norm = 1 := by
        have := congrArg Zsqrtd.norm hc
        rw [Zsqrtd.norm_mul, hA, hD] at this
        have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
        exact (mul_right_eq_self₀.mp this.symm).resolve_right hm0
      have hcU : (c.re, c.im) ∈ unitsZ := by
        have h1 : c.re ^ 2 + c.im ^ 2 = 1 := by
          have := Zsqrtd.norm_def c
          rw [hcn] at this
          linear_combination -this
        rcases norm_eq_one_cases (c := (c.re, c.im)) h1 with h | h | h | h <;>
          rw [h] <;> simp [unitsZ]
      have hcc : c * star c = 1 := by rw [← Zsqrtd.norm_eq_mul_conj, hcn]; simp
      refine ⟨conjZ (c.re, c.im), (unitsZ_props hcU).2.1, ?_⟩
      have hA' : A = D * star c := by
        calc A = A * (c * star c) := by rw [hcc, mul_one]
          _ = D * star c := by rw [hc]; ring
      have hB' : B = c * Q := by
        have h1 : D * (star c * B) = D * Q := by rw [hYDQ, ← hAB, hA']; ring
        have h2 := mul_left_cancel₀ hD0 h1
        calc B = (c * star c) * B := by rw [hcc, one_mul]
          _ = c * Q := by rw [mul_assoc, h2]
      simp only [F]
      refine Prod.ext (toG_injective ?_) (toG_injective ?_)
      · rw [toG_gmul, toG_conjZ, hα0]; exact (hA'.trans (mul_comm _ _)).symm
      · rw [toG_gmul, (unitsZ_props hcU).2.2.1, hβ0]; exact hB'.symm
    · rintro ⟨e, he, rfl⟩
      obtain ⟨hee, -, -, hen⟩ := unitsZ_props he
      have hen' : (toG e).norm = 1 := by rw [norm_toG]; exact hen
      have hcn' : (toG (conjZ e)).norm = 1 := by
        rw [toG_conjZ, Zsqrtd.norm_conj]; exact hen'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← norm_toG, toG_gmul, Zsqrtd.norm_mul, hen', hα0, hD, one_mul]
      · rw [← norm_toG, toG_gmul, Zsqrtd.norm_mul, hcn', hβ0, hQ, one_mul]
      · apply toG_injective
        simp only [F]
        rw [toG_gmul, toG_gmul, toG_gmul, hα0, hβ0, show toG y = D * Q from hYDQ.symm]
        linear_combination (D * Q) * hee
  rw [hfib, Finset.card_image_of_injOn]
  · rfl
  · intro e1 he1 e2 he2 h
    simp only [F, Prod.mk.injEq] at h
    have h1 := congrArg toG h.1
    rw [toG_gmul, toG_gmul, hα0] at h1
    exact toG_injective (mul_right_cancel₀ hD0 h1)

theorem gmul_mem_normFiber {m n : ℕ} {a b : ℤ × ℤ} (ha : a ∈ normFiber m) (hb : b ∈ normFiber n) :
    gmul a b ∈ normFiber (m * n) := by
  rw [mem_normFiber] at ha hb ⊢
  have h := congrArg Zsqrtd.norm (toG_gmul a b)
  rw [Zsqrtd.norm_mul, norm_toG, norm_toG, norm_toG, ha, hb] at h
  rw [h]; push_cast; ring

theorem heckeCoeff_zero (d : ℕ) : heckeCoeff d 0 = 0 := by
  rw [heckeCoeff]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q hq => ?_)
  have h := mem_normFiber.mp hq
  push_cast at h
  have h1 : q.1 = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
  have h2 : q.2 = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
  simp [gz, h1, h2]

/-- **`HeckeMult d` holds for every `d`.** -/
theorem heckeMult (d : ℕ) : HeckeMult d := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at hmn; subst hmn
    simp [heckeCoeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at hmn; subst hmn
    simp [heckeCoeff_one]
  have key : 4 * ∑ y ∈ normFiber (m * n), psi d y =
      (∑ a ∈ normFiber m, psi d a) * (∑ b ∈ normFiber n, psi d b) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    simp_rw [← psi_mul]
    rw [← Finset.sum_fiberwise_of_maps_to' (s := normFiber m ×ˢ normFiber n)
      (t := normFiber (m * n)) (g := fun x : (ℤ × ℤ) × (ℤ × ℤ) => gmul x.1 x.2)
      (fun x hx => gmul_mem_normFiber (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2)
      (psi d), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_const, card_mul_fiber hm hn hmn hy]
    simp
  rw [heckeCoeff_eq_sum_psi, heckeCoeff_eq_sum_psi, heckeCoeff_eq_sum_psi]
  linear_combination (1 / 16) * key

/-- **Final form**: the two literature Props from the prime-power recursion of `heckeCoeff` at
split primes (a statement about `ℤ[i]`) and Gauss's point count on `y² = x³ − x`. -/
theorem literature_hecke_fe_of_split_gaussPointCount
    (hS : ∀ d : ℕ, d % 8 = 5 → Squarefree d → HeckePrimePowSplit d) (h1 : GaussPointCount) :
    HeckeContinuation5 ∧ ZInQ.Literature.FunctionalEquation5 :=
  literature_hecke_fe_of_mult_split_gaussPointCount (fun d _ _ => heckeMult d) hS h1

end ZInQ.Contrib.HeckeFE
