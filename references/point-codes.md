# Rational points and doubling fibers

The input is a tuple of five rational codes for the long equation

$$
y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6.
$$

A code $(p,m,d)$ denotes $(p-m)/(d+1)$. Equal rational numbers can have different codes. The tests compare rational values. All algorithmic definitions live in `EffectiveBSD.RationalPoints`.

The [Lean examples file](../lean/EffectiveBSD/RationalPoints/PointChecks.lean) contains executable checks. This is the same rational encoding used by the [rank search](../lean/EffectiveBSD/Kummer/RationalRank.lean).

## Main interface

| Definition or theorem | Purpose |
| --- | --- |
| `curve_ofCurve`, `curve_surjective` | Every rational long model has an input code. |
| `prim_valid`, `valid_iff` | The decision test on codes is equivalent to Mathlib's `IsElliptic`. |
| `prim_repair`, `repair_of_valid`, `repair_isElliptic` | A total family of elliptic equations. Singular inputs map to $y^2=x^3-x$, while every elliptic input is unchanged. |
| `points_surjective`, `represents_points`, `prim_pointCode` | A surjective enumeration of the actual group and its primitive recursive realization on codes. |
| `eqCode_iff`, `Represents.neg`, `Represents.add`, `represents_diff` | Comparison and arithmetic on valid codes agree with Mathlib's point group. |
| `Quartic.exists_index`, `Quartic.candidate_injective` | Every rational root occurs in the finite grid, and distinct indices give distinct rational numbers. |
| `half_abscissa`, `ordinate_cases` | Every finite half occurs among the searched candidates. |
| `halfTest_iff` | A Boolean test for a represented point to be a multiple of two. |
| `primrec_D`, `computable_D`, `D_iff` | A uniform decision procedure for equality modulo twice the group on enumeration indices. |
| `twoCount_eq`, `primrec_twoCard`, `computable_twoCard` | An executable count of the entire doubling kernel, including the identity. |

The group for a code $c$ is `(curve c).toAffine.Point`, the nonsingular rational points including the point at infinity. The underlying Mathlib group and the numbers used by the machine are linked by `Represents`. An arbitrary affine input is checked for both the curve equation and nonsingularity before entering the enumeration. Off-curve or singular inputs give the identity. The tests also work on the nonsingular group of a singular model. To invoke a theorem requiring an elliptic equation on every input, use the repaired family.

## Search proof

Write $x,y$ for the coordinates of a half of a finite target with first coordinate $u$. Its tangent is nonvertical, because a vertical tangent gives the identity. Clearing the slope denominator in the affine addition law gives

$$
x^4=4ux^3+(b_4+b_2u)x^2+(2b_6+2b_4u)x+b_8+b_6u.
$$

For a monic quartic $x^4=ax^3+bx^2+cx+d$, clearing the coefficient denominators shows that the reduced denominator of every rational root divides any common denominator $M$. A triangle inequality gives the bound $1+|a|+|b|+|c|+|d|$ on its absolute value. With an integer upper bound $B$, the candidates are $(i-MB)/M$ for $0\le i\le2MB$.

For each candidate, completing the square gives

$$
(2y+a_1x+a_3)^2=(a_1x+a_3)^2+4(x^3+a_2x^2+a_4x+a_6).
$$

On a nonnegative ratio $N/D$ that is a rational square, $\sqrt{ND}/D$ is the exact square root. Integer square root therefore suffices. Both possible signs are checked against nonsingularity and exact equality of the double with the target. This final test discards spurious candidates, including candidates from nonsquare values.

At the identity, every nonzero element of the kernel has $y=-(a_1x+a_3)/2$. The coordinate $z=4x$ satisfies

$$
z^3+b_2z^2+8b_4z+16b_6=0.
$$

Multiplication by $z$ embeds this cubic in the same quartic procedure. The nonsingularity and equation test discards any spurious zero. Injectivity of the grid makes direct counting exact.

These are finite searches with proved bounds. They carry no polynomial-time assertion. In particular, the existence test for halves uses a grid covering the rational roots and generally inspects additional candidates. This group computation supplies the lower-bound and torsion parts of a rank search. It makes no assertion about computability of Selmer groups, analytic enclosures or termination of a separate rank algorithm.
