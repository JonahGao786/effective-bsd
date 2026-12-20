/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
An actual rational disk for A3.finiteValue at each pair of truncation
and precision indices.
-/
import Executable.Kernel
import A3.Tail

namespace EffectiveBSD.Executable

open A3

def decodeQ (r : RC) : ℚ := ((r.1.1 : ℚ) - r.1.2) / ((r.2 : ℚ) + 1)
def decode (z : CQ) : G := (decodeQ z.1, decodeQ z.2)

theorem val_decode (z : CQ) : val (decode z) = CQ.val z := by
  apply Complex.ext <;> simp [val, CQ.val, decode, decodeQ, RC.val]

def coeffQ (d i j : ℕ) : G :=
  let u := ((i : ZMod 4), (j : ZMod 4))
  let w := if d % 2 = 0 then evenCode u else unitCode u
  let t := symbolCode (i^2+j^2) (oddBase d)
  div (mul (decode t) (decode w)) 4

theorem val_coeffQ (d i j : ℕ) :
    val (coeffQ d i j) = coeff d i j := by
  by_cases h : d % 2 = 0 <;>
    simp [coeffQ, coeff, localU, h, val_decode, val_unitCode, val_evenCode] <;> ring

def shiftQ (m i : ℕ) : ℚ := ((i % (m+1) : ℕ) : ℚ) / ((m:ℚ)+1)

@[simp] theorem shiftQ_cast (m i : ℕ) : (shiftQ m i : ℝ) = shift m i := by
  simp [shiftQ, shift]

def blockDisk (m i j n : ℕ) (q : ℚ) (s : ℕ) : Disk :=
  let a := shiftQ m i
  let b := shiftQ m j
  (∑ p ∈ square n, direct a b p q s) + ∑ p ∈ square n, dual a b p q s

theorem blockDisk_rep (m i j n : ℕ) :
    Represents (finiteBlock m i j n) (fun s => blockDisk m i j n (piApprox s) s) := by
  have hr := Represents.sum (square n) (direct_rep (shiftQ m i) (shiftQ m j))
  have hd := Represents.sum (square n) (dual_rep (shiftQ m i) (shiftQ m j))
  simpa only [blockDisk, finiteBlock, shiftQ_cast] using hr.add hd

/-- Skip zero characters before evaluating any exponentials. -/
def weightedDisk (d i j n : ℕ) (q : ℚ) (s : ℕ) : Disk :=
  let c := coeffQ d i j
  if c = 0 then 0 else scale c (blockDisk (modulus d - 1) i j n q s)

theorem weightedDisk_rep (d i j n : ℕ) :
    Represents (coeff d i j * finiteBlock (modulus d - 1) i j n)
      (fun s => weightedDisk d i j n (piApprox s) s) := by
  have hw := (blockDisk_rep (modulus d - 1) i j n).scale (coeffQ d i j)
  rw [val_coeffQ] at hw
  by_cases h : coeffQ d i j = 0 <;>
    simpa only [weightedDisk, scale, h, ↓reduceIte] using hw

def finiteDisk (d n s : ℕ) : Disk :=
  let q := piApprox s
  let M := modulus d
  scale (((M : ℚ)⁻¹, 0) : G)
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, weightedDisk d i j n q s)

theorem finiteDisk_rep (d n : ℕ) :
    Represents (finiteValue d n) (finiteDisk d n) := by
  let M := modulus d
  have h := Represents.sum (Finset.range M) (fun i =>
    Represents.sum (Finset.range M) (fun j => weightedDisk_rep d i j n))
  refine (h.scale ((M : ℚ)⁻¹, 0)).of_eq ?_
  simp [M, val_mk, finiteValue, div_eq_mul_inv, mul_comm]

end EffectiveBSD.Executable
