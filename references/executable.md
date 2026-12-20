# Executable congruent-number search

The analytic and numerical interfaces are separate. The [A3 proof](computability.md) gives a uniform Turing-computable approximation
by an existence theorem. The [Lean solver](../lean/Executable/Decide.lean)
constructs a concrete algorithm over natural numbers, integers and normalized rationals.
The overlap with A3 is the exact character table and symbol, the central
identity, and its explicit lattice truncation bound.

## Triangle branch

For positive d, use parameters 0 < v < u and test whether

$$
  t=d\,u v(u^2-v^2)
$$

equals the square of its integer square root k. A hit has k positive and
gives integer sides d(u²−v²), 2duv, d(u²+v²) and denominator k. Their squared
lengths satisfy Pythagoras. The product of the legs equals 2dk².
Conversely, let positive integers a,b,c,r satisfy a²+b²=c² and ab=2dr².
Take u=c+a and v=b. Then u²−v²=2au and t=(2dru)². These formulas
prove both directions directly, including nonprimitive triples. At pass i,
the program tests u up to 64(i+1). The repeated finite searches suffice
for termination upon any positive certificate, irrespective of its height.

## Rational complex disks

A disk consists of a pair of rationals and a rational radius. A stream
represents z if every disk contains z and its radii tend to zero. Disk
addition is componentwise. Multiplication by an exact c scales the radius
by |Re c|+|Im c|. A fixed finite sum of representing streams still represents
the sum. The limit is taken at fixed truncation, before any attempt to
increase the lattice square. This distinction avoids a uniformity assumption.

At precision index s put δ=4⁻ˢ. Machin's identity

$$
  \pi=16\arctan(1/5)-4\arctan(1/239)
$$

gives the approximation p. In both arctangent series use 2s terms.
The alternating remainder bounds are at most δ, even at s=0. Round down
to a multiple of δ and clamp to [0,4]. Hence |π−p|≤21δ.

For a Gaussian rational z of nonpositive real part put

$$
  j = 1+\operatorname{log2}\lfloor 4(|\Re z|+|\Im z|)\rfloor,
  \qquad w=z/2^j .
$$

Lean uses log2(0)=0. The chosen depth ensures |w|≤1/4. Both πw and pw
are in the closed left half-plane, and |(π−p)w|≤1. The inequality
|exp u−1|≤2|u| for |u|≤1 gives |exp(πw)−exp(pw)|≤11δ.
Taylor summation through degree s at pw costs a recurrence with one complex
multiplication and one positive integer division per term. The truncation
error is at most 2/(s+1)!. Round each coordinate down on the same δ grid.
The initial radius is therefore 13δ+2/(s+1)!.

Recover exp(πz) by j repeated squarings. If an intermediate disk has radius
r≤1 and its true target has norm at most one, its center has norm at most two.
Factoring the difference of squares bounds the new error by 3r before rounding.
After rounding the radius is 3r+2δ. For r>1 use the closed unit disk instead.
For each fixed j, induction shows the radii tend to zero. Eventually the
r>1 fallback is unused at each step.

## Central-value branch

For each shift and lattice point, write g=x+a+(y+b)i and Q=|g|².
The direct term is (g/Q) exp(−πQ). Interpret the prefactor as zero when Q=0,
using Lean's field convention. The dual term uses g₀=x+iy and Q₀=|g₀|²,

$$
  (-i g_0/Q_0)\exp\big(\pi(-Q_0+2i(ax+by))\big).
$$

Combining the phase with the decay makes each term a single exponential
times an exact Gaussian rational. For d squarefree take M=4d when d is odd
and M=2d when d is even. The M² residue pairs are weighted by the exact
character coefficients of A3. Zero weights skip the whole block.
Sum over |x|,|y|≤n and divide by M. Add the proven A3 truncation radius

$$
  36M(M+1)/2^{2n^2}.
$$

A disk excludes zero if either coordinate has absolute value greater than
the radius. If this test fails, every z enclosed satisfies |z|≤3r. If
the central value differs from zero, first choose n≥3 so the analytic
tail is less than one sixth of its norm. At that fixed n choose s≥16
so the finite disk radius is also less than one sixth of its norm.
This forces exclusion. The map
i ↦ (Nat.unpair(i).1 + 3, Nat.unpair(i).2 + 16) covers the whole required
quadrant. No choice of analytic data, convergence modulus or rank oracle
is part of the executable code.

## Dovetailing

Zero receives an immediate negative answer. Otherwise the input is reduced
to its squarefree part d and both tests concern d. The triangle test goes
first at each pass. The Gaussian test runs only when d mod 8 is 1, 2 or 3.
The proof of the analytic negative specification uses the BSD rank statement
and the previously established sign theorem for residues 5, 6 and 7. The
program still searches for triangles in the latter classes, so each positive
answer has a geometric witness.

The proof-erased total search uses Nat.find with a termination proof.
The public interpreter loop uses Lean's least-fixed-point treatment of
Option. A finite hit at pass t bounds its evaluation by t+1 inspected
passes. This supplies a direct route from the same mathematical termination
statement to an executable command line without requiring any proof of BSD
at runtime.



See [the run instructions](../lean/README.md) for the three interpreter commands.
The solver and its proofs use the same stage function. The separate
[Python search](lattice.md) groups the Gaussian sums differently.
