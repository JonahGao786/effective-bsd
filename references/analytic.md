# Rank certificates over the rationals

The proof of the algorithm is in §3 of [the paper](../paper/EffectiveBSD.pdf). It uses modularity and the rank equality in the [pinned Family 386 preprint](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf). The analytic computations use the completed function, including the gamma and conductor factors. A certificate is finite evidence relative to these theorems. The programs and their analytic error analysis have not been verified in a proof assistant.

## Reading a certificate

* `model` holds the five coefficients a₁, a₂, a₃, a₄, a₆ in that order, as reduced signed decimal fractions with positive denominators. Integers omit the denominator. [Large numerals](../algorithms/numerals.py) are handled in blocks without changing the interpreter's conversion limit.
* `conductor`, `sign` give the only pair surviving the recorded functional equation tests. The [local arithmetic](local.md) determines all Fourier coefficients and a list of at most 56 signed candidates. Each row of `fe_trials` gives the numerator and denominator of a positive argument t, followed by a nonnegative precision h. The verifier recomputes the intervals for both sides of equation (5) of the paper at each trial, keeping intersecting intervals. Any list of successful eliminations works.
* `two_torsion_order` counts the rational halves of the origin. `independent_mod_two` is a list of points on the **input** curve, recorded as rational coordinate pairs. The verifier checks membership and the absence of a rational half for every nonempty subset sum. These points need only be independent modulo doubling. Their subgroup need not have index one. Subtracting the base-two logarithm of the torsion count from the list length, with a minimum of zero, gives the certified lower bound k.
* `rank` must equal k. At `accuracy` h the verifier recomputes the interval for the completed derivative of order k at 1. The two endpoints of `completed_derivative` are `low` and `high` divided by 2 to the power `bits`. It requires both endpoints and the exponent to match, and zero to lie outside the closed interval.

For verification against a specific curve supply the coefficients after the file name. With no coefficients the verifier checks the curve recorded in the file. The reference checker reuses the local, fiber and interval arithmetic, and bypasses the search. A hand-crafted record can request arbitrarily large finite computations. Use process resource limits on untrusted files.

## Search schedule

[The generator](../algorithms/rank.py) starts with the identity alone. After that it doubles the x-height bound from 1. It enumerates the integral short model obtained from the minimal long equation, reaching each rational point up to negation. Suppose the original integral short model was reduced by scalings of product u and the minimal equation is made short and integral with scale v. Then multiplying short x and y by (u/v)² and (u/v)³ returns to the first short model. The intervening translations and shear vanish between short equations in characteristic zero. The code checks the coefficient identities and applies the inverse initial change of coordinates. The verifier checks all resulting points on the original curve.

For i starting at zero use h = 16 + 4i. The degree of the tested derivative can increase with i. Once the point classes span the quotient it is constantly the true rank. Every finite stage has finitely many exact comparisons and interval operations. No practical upper bound on the successful height is assumed. The implementation uses trial division and exhaustive point counting. Time and memory can become prohibitive even at moderate input lengths.

## Enclosure details

[The arithmetic](../algorithms/enclosure.py) works in units of 1/U for U = 2 to the working precision. For intervals with integer endpoints, add endpoint pairs and negate by reversing them. For multiplication take the minimum and maximum of the four corner products, then divide by U rounding down and up. Reciprocals of positive intervals use the reversed endpoints as divisors of U². The lower integer bound on U/√N is the integer square root of the floor of U²/N. The next integer suffices for the upper bound unless the square is exact.

For arctangent use the alternating series with error at most the next term. In the positive inverse hyperbolic tangent series the term ratio is at most 1/4, so a tail starting at a term of at most one unit costs at most two units. Machin's formula uses 16 arctan(1/5) − 4 arctan(1/239). For exp(−x) the bound [0,1/U] is sufficient when x is at least the working bit count. Otherwise halve to [0,1/2]. Compute successive terms by multiplying by the reduced argument and dividing by the index. Stop at index j when 2ʲ j! ≥ U. One unit for the alternating remainder suffices. Intersect with [0,1] and square back. For fixed arguments the number of halvings stays bounded as precision increases. At most a linear number of series terms in the working bit count is needed. In the exponential recurrence the error from an earlier term is contracted by at least a factor of two on each step. Outward rounding thus gives errors tending to zero, including the at most quadratic accumulation in the sum of terms.

[The quadrature](../algorithms/analytic.py) uses the finite Taylor plan in Lemma 3.2. For a block with T = 2ⁱ and α = 3πT/√N, the exponential sum has coefficient of degree j

    ((−α)^j / j!) * sum_{n=1}^M a_n exp(−α n) n^j.

Multiply the truncated series by the kth power of the truncated logarithm series. Twice the integrated polynomial is the sum over even j of its jth coefficient multiplied by 2T/((j+1)3ʲ). The interval arithmetic is repeated at higher precision until the reported width meets the target. At a fixed h neither the Fourier cutoffs nor the number of Taylor terms depends on working precision. The analytic truncation bounds leave slack for endpoint rounding. Thus the width check eventually passes. For the level search and the order-zero specialization one tail alone is widened by 2 to the power −h−4 on each side.

## Separate numerical check

[check_ranks.py](../scripts/check_ranks.py) uses decimal Gauss–Legendre quadrature with two orders, direct evaluation of exponentials on the integration interval and the same integer Fourier data. It never uses the dyadic Taylor blocks to compute its reference values. The comparison includes derivatives of order up to 33. It is a check for numerical mistakes. The guarantee comes from the truncation proof and outward rounding.

The six models come from [Cremona's tables](https://johncremona.github.io/ecdata/), [the rank-four example](https://wstein.org/rank4/intro.html) and [Rubinstein's table](https://www.math.uwaterloo.ca/~mrubinst/elliptic_curves/records/rank_5.html). The [examples](../verification/examples/rank5.json) record points found by the program without using the tabulated generators.
