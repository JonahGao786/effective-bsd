# Uniform rank computation in Lean

The [main file](../lean/EffectiveBSD/Small/General.lean) proves

```lean
theorem computable_code_rank (bsd : BSD.MainStatement) (hmod : XL.Modularity) :
    Computable codeRank
```

Here `Computable` is Mathlib's notion of Turing computability, expressed through partial recursive functions and encodings. The companion `rank_algorithm` gives a single function from long Weierstrass codes to natural numbers. It proves agreement with `Module.finrank ℤ E.toAffine.Point` for the encoding of every nonsingular rational Weierstrass curve $E$. The value on singular codes is the rank of the repaired curve $y^2=x^3-x$.

Both premises are mathematical propositions from the pinned release.

* [BSD.MainStatement](../lean/OAI/NumberTheory/BSD/Statement.lean) gives the existence of the $L$-function and the equality of ranks in the upstream conventions.
* [XL.Modularity](../lean/OAI/NumberTheory/RankCircuits/XL/Modularity.lean) supplies an atlas for a form at some level with the full local polynomials of the given curve, Euler recursions, Fricke symmetry and conditions on level primes. It does not supply a computable level or the conductor formula.

The [optional application](../verification/upstream/WithFamily.lean) names the two implementations. Only the local implications and their actual proof dependencies are in the [standalone audit](../verification/lean/README.md). The executable Python certificate generator uses different quadrature and its code is outside the formal proof.

## How the proof supplies all algorithmic ingredients

1. **Point classes.** The [point algorithms](point-codes.md) enumerate every point and decide whether a difference is divisible by two. Invalid point codes decode to the identity. The [finite prefix count](../lean/EffectiveBSD/Kummer/ClassAlgorithm.lean) counts first occurrences of new classes. Its maximum is $2^r T$, where $T$ is the number of points killed by two and $r$ is the rank. It reaches the maximum since the quotient is finite and the enumeration is onto. [Finite generation](../lean/EffectiveBSD/Kummer/AffineGeneration.lean) follows from the finite rank and the height theory available in Mathlib. No heights are computed by this lower search.
2. **Fourier coefficients.** Scale by the product of the coefficient denominators and put $D=|\Delta|$ on this integral equation. Omit every prime dividing $D$. The [retained coefficients](coefficients.md) $b_n$ are primitive recursive signed integers. The formal [series and product](../lean/EffectiveBSD/GoodEuler/AnalyticProduct.lean) have the same analytic values far to the right. The [finite correction](../lean/EffectiveBSD/GoodEuler/FiniteCorrection.lean) is nonzero on $\Re s\ge1$. Thus the new function has the same order at one. This argument allows an omitted prime of good reduction.
3. **Level bound.** A [calculation at cusps](level.md) with lower unipotent translates of the form, Hecke relations at every prime and the Galois action on Fourier coefficients bounds the exponents of the level. The [argument modulo 16](level-two.md) excludes a factor of 512. The [integral calculation](level-linear.md) gives $N\mid144D$. The Galois action used here is [proved by the bundled modules](../lean/EffectiveBSD/Level/Assembly.lean). [SharpAssembly](../lean/EffectiveBSD/Level/SharpAssembly.lean) combines the bounds for the given inputs without a newform identification.
4. **Uniform growth.** Set $g(t)=\sum_{n\ge1} b_n e^{-2\pi nt}$. With $U=144D$, the [transferred estimate](../lean/EffectiveBSD/GoodEuler/GrowthCost.lean) and [assembly](../lean/EffectiveBSD/Small/Rank.lean) give
   $$
   |g(t)|\le Ht\quad(0<t\le1),\qquad
   H=144 U^3\prod_{p\mid D}(1+p^3+p^5).
   $$
   The full form has a quadratic estimate at zero by Fricke symmetry. Removing each Euler polynomial costs the corresponding integer factor. Weakening the resulting $t^2$ to $t$ on this interval is enough. [CorrectionCost](../lean/EffectiveBSD/GoodEuler/CorrectionCost.lean) and `prim_growthCost` make $H$ primitive recursive.
5. **Order at one.** For $k\ge0$ put $J_k=\int_0^\infty g(t)(\log t)^k\,dt$. The [Mellin argument](../lean/EffectiveBSD/Mellin/GoodEuler.lean) gives `IsLeast {k | J k ≠ 0} r`. The analytic normalization includes a gamma factor which is a unit at one. It need not preserve the individual higher derivatives.
6. **Effective approximation.** Substitute $t=e^x$ and integrate the new function $f(x)=e^x g(e^x)x^k$ on $[-R,R]$. In the following bounds $R$ is a natural number. The [tail bound](../lean/EffectiveBSD/B3/Tails.lean) is $(H+1440)k!/2^R$. Put
   $$
   M=1440(3^R)^5,\qquad A=4\cdot 3^R M(k+1)(R+1)^k .
   $$
   The [first $m$ Fourier terms](../lean/EffectiveBSD/B3/Series.lean) approximate $g(e^x)$ with error at most $M/(m+1)$ throughout the interval. The [lifted function](../lean/EffectiveBSD/B3/Lift.lean) is bounded by $A$ and Lipschitz with the same constant. The error for $n+1$ equal [rectangles](../lean/EffectiveBSD/B3/Riemann.lean) is at most $A(2R)^2/(n+1)$. All three bounds have computable moduli. [Moments](../lean/EffectiveBSD/B3/Moments.lean) constructs simultaneous approximations in the model, order and accuracy. The large constants make this argument expensive in practice.
7. **Search.** Dovetail the order, precision and point prefix. A certified nonzero moment of order $k$ gives $r\le k$. The condition that the prefix represent at least $2^kT$ classes gives $k\le r$. For $k=r$ there is a successful choice of both other indices. The [finite-stage search](../lean/EffectiveBSD/Kummer/AnalyticSearch.lean) yields the required total computability proof.

The Python program uses a [logarithmic trapezoidal rule](moments.md). Its examples test the mathematical method. They are independent of the Lean existence proof.

## Other formal consequences

* The [torsion procedure](torsion.md) enumerates the full rational torsion without rank, modularity or a torsion classification. The [rational-angle application](../lean/EffectiveBSD/Small/Angles.lean) combines this with rank, returning the rational sides when they exist. Extra torsion matters even at rank zero.
* The [semistable test](../lean/EffectiveBSD/GoodEuler/SemistableTest.lean) checks $\gcd(c_4,\Delta)=1$ for the specified integral equation. When it succeeds on an elliptic input, [the level](../lean/EffectiveBSD/GoodEuler/SemistableLevel.lean) equals the radical of the raw discriminant. A failed test gives no such conclusion. The [root sign theorem](../lean/EffectiveBSD/GoodEuler/RootSign.lean) proves the sign is $(-1)^r$ from the order of vanishing for any completion satisfying the indicated functional equation.
* The [other two rank reductions](../lean/EffectiveBSD/Kummer/RationalRank.lean) use different extra data. One takes uniform intervals for the completed derivatives. The other uses the abelian-variety comparison and dyadic Selmer orders. Neither is needed to prove `computable_code_rank`.
