/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Two-parameter search for a positive certificate. Given any integer
right triangle (a,b,c) of area n d², choose u=c+a and v=b. No primitive
triple factorization, parity condition, or gcd argument is required.
-/
import EffectiveBSD.Witness
import Mathlib.Data.Nat.Sqrt

namespace EffectiveBSD.Executable

def areaTest (d u v : ℕ) : Bool :=
  let t := d*u*v*(u^2-v^2)
  decide (0 < v ∧ t.sqrt^2 = t)

theorem areaTest_sound {d u v : ℕ} (hd : 0 < d) (hvu : v < u)
    (h : areaTest d u v = true) : CongruentNumber d := by
  let k := Nat.sqrt (d*u*v*(u^2-v^2))
  have hvk : 0 < v ∧ k^2 = d*u*v*(u^2-v^2) := of_decide_eq_true h
  have hv := hvk.1
  have hu := hv.trans hvu
  have hsub : 0 < u^2-v^2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hvu (by decide))
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk => by
    have ht : 0 < d*u*v*(u^2-v^2) := by positivity
    rw [← hvk.2, hk] at ht
    simp at ht
  apply (congruent_iff_witness d).mpr
  refine ⟨d*(u^2-v^2), d*(2*u*v), d*(u^2+v^2), k,
    by positivity, by positivity, by positivity, hk, ?_, ?_⟩
  · have he : u^2-v^2 + v^2 = u^2 := Nat.sub_add_cancel (by omega)
    have e : (u^2-v^2)^2 + (2*u*v)^2 = (u^2+v^2)^2 := by
      calc
        _ = (u^2-v^2)^2 + 4*u^2*v^2 := by ring
        _ = (u^2-v^2)^2 + 4*(u^2-v^2+v^2)*v^2 := by rw [he]
        _ = (u^2-v^2+v^2+v^2)^2 := by ring
        _ = _ := by rw [he]
    rw [← sq, ← sq, ← sq, mul_pow d, mul_pow d, mul_pow d, ← mul_add, e]
  · rw [← sq k, hvk.2]
    ring

theorem areaTest_complete {d : ℕ} (h : CongruentNumber d) :
    ∃ u v, v < u ∧ areaTest d u v = true := by
  obtain ⟨a,b,c,r,ha,hb,_,_,ht,he⟩ := (congruent_iff_witness d).mp h
  have hbc : b ≤ c := by nlinarith
  have hs : (c+a)^2 - b^2 = 2*a*(c+a) := by
    apply Nat.sub_eq_of_eq_add
    nlinarith
  have hsq : d*(c+a)*b*((c+a)^2-b^2) = (2*d*r*(c+a))^2 := by
    rw [hs]
    calc
      _ = 2*d*(c+a)^2*(a*b) := by ring
      _ = _ := by rw [he]; ring
  refine ⟨c+a,b, by omega, ?_⟩
  simp [areaTest, hb, hsq, Nat.sqrt_eq']

/-- A first pass uses parameters up to 64. Repeated passes exhaust all pairs. -/
def positive (d i : ℕ) : Bool :=
  decide (∃ u < 65 + 64*i, ∃ v < u, areaTest d u v = true)

theorem positive_iff {d : ℕ} (hd : 0 < d) :
    (∃ i, positive d i = true) ↔ CongruentNumber d := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨u,_,v,hvu,hv⟩ := of_decide_eq_true h
    exact areaTest_sound hd hvu hv
  · intro h
    obtain ⟨u,v,hvu,hv⟩ := areaTest_complete h
    exact ⟨u, decide_eq_true ⟨u, by omega, v, hvu, hv⟩⟩

end EffectiveBSD.Executable
