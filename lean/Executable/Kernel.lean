/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Each direct or dual lattice summand is a Gaussian rational times a single
exponential with nonpositive real part in its argument. This avoids taking
products of approximate disks.
-/
import Executable.Exponential
import A3.Decay

open ZInQ.Contrib.HeckeFE

namespace EffectiveBSD.Executable
open A3

def shifted (a b : ℚ) (p : Lattice) : G := ((p.1:ℚ) + a, (p.2:ℚ) + b)
def squareNorm (u : G) : ℚ := u.1^2 + u.2^2

theorem val_shifted (a b : ℚ) (p : Lattice) :
    val (shifted a b p) = gz a b p := by
  simp [shifted, val_mk, gz]

theorem squareNorm_cast (a b : ℚ) (p : Lattice) :
    (squareNorm (shifted a b p) : ℂ) = (gq a b p : ℂ) := by
  simp [squareNorm, shifted, gq]

def direct (a b : ℚ) (p : Lattice) (q : ℚ) (s : ℕ) : Disk :=
  let u := shifted a b p
  let t := squareNorm u
  scale (div u t) (expPi (-t, 0) q s)

theorem direct_rep (a b : ℚ) (p : Lattice) :
    Represents (radial a b p) (fun s => direct a b p (piApprox s) s) := by
  let u := shifted a b p
  let t := squareNorm u
  have ht : 0 ≤ t := by unfold t squareNorm; positivity
  refine ((expPi_rep (-t, 0) (neg_nonpos.mpr ht)).scale (div u t)).of_eq ?_
  rw [val_div, radial, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  simp [t, u, val_mk, val_shifted, squareNorm_cast]

def phase (a b : ℚ) (p : Lattice) : ℚ :=
  2 * (a*p.1 + b*p.2)

def dual (a b : ℚ) (p : Lattice) (q : ℚ) (s : ℕ) : Disk :=
  let u := shifted 0 0 p
  let t := squareNorm u
  let c := mul (0, -1) (div u t)
  scale c (expPi (-t, phase a b p) q s)

theorem dual_rep (a b : ℚ) (p : Lattice) :
    Represents (dualTerm a b p) (fun s => dual a b p (piApprox s) s) := by
  let u := shifted 0 0 p
  let t := squareNorm u
  have ht : 0 ≤ t := by unfold t squareNorm; positivity
  have harg :
      (Real.pi : ℂ) * val (-t, phase a b p) =
      (-(Real.pi : ℂ) * (gq 0 0 p : ℂ)) +
      2 * (Real.pi : ℂ) * Complex.I * ((a : ℝ) * (p.1 : ℂ) + (b : ℝ) * (p.2 : ℂ)) := by
    simp [t, u, val_mk, squareNorm_cast, phase]
    ring
  refine ((expPi_rep (-t, phase a b p) (neg_nonpos.mpr ht)).scale
    (mul (0,-1) (div u t))).of_eq ?_
  rw [harg, Complex.exp_add, val_mul, val_div, dualTerm, ech, radial, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_neg]
  simp [u, t, val_mk, val_shifted, squareNorm_cast]
  ring

end EffectiveBSD.Executable
