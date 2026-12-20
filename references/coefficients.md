# Computing the coefficients away from the discriminant

The local [formal Euler product](../lean/EffectiveBSD/GoodEuler/FormalProduct.lean) has computable coefficients for all five-coefficient rational models. The input representation is described in [Rational points and doubling fibers](point-codes.md). The local namespace is `EffectiveBSD.GoodEuler`.

Theorem `prim_goodCoeff` proves that a pair of naturals representing the signed coefficient is primitive recursive in both the model and the index. Theorem `goodCoeff_eulerProduct` identifies its value with the coefficient of Mathlib's `ArithmeticFunction.eulerProduct`. This result concerns a formal product. Analytic convergence, the comparison of orders at the center and the required rate of approximation are separate questions.

## Local arithmetic

`integralize` scales each coefficient by the appropriate power of the product of the five denominators. `integralize_eq` proves that this comes from an admissible change of variables. A prime may be omitted even if the original curve has good reduction there. The omitted set depends on the supplied presentation.

For primes away from the resulting raw discriminant, `pointCount` checks all p² affine pairs and adds one. `pointCount_eq` proves equality with Mathlib's point cardinality. `localPolynomial_good` proves that the polynomial in the upstream Hasse–Weil definition is exactly 1−tX+pX² for the computed trace t. The proof includes residue characteristics 2 and 3.

The auxiliary theorem `integral_change` works over an integrally closed domain R. If an admissible change (u,r,s,t) over its fraction field carries the elliptic integral equation V to the elliptic integral equation W, then u¹²=Δ(V)/Δ(W) is a unit. Thus u is a unit of R. Subtracting the transformation equations for b₈ and r b₆ gives

    r⁴ = b₄(V)r² + (u⁶b₆(W)+2b₆(V))r + b₈(V)−u⁸b₈(W).

The monic quartic forces r into R. The a₂ and a₆ relations successively give monic quadratics for s and t. Consequently a good integral equation and its minimal model have isomorphic reductions, also at 2 and 3. This extends the range of the upstream lifting argument. The proof reuses the upstream good-reduction and point-bijection results.

## Omitted factors and the central order

An omitted prime need not be bad. Put $X=p^{-s}$. For good reduction the polynomial is $1-a_pX+pX^2$. Each first coordinate has at most two ordinates, even in characteristic two, so $1\leq\#E(\mathbf F_p)\leq 2p+1$ and $|a_p|\leq p$. At $s=1$ the factor is exactly $\#E(\mathbf F_p)/p$, which is positive. At bad reduction the factors are $1$, $1-1/p$ or $1+1/p$. Thus if $L$ is the entire Hasse–Weil function, multiplication by all omitted polynomials at $p^{-s}$ preserves its order at one. For $\Re s$ sufficiently large the result is exactly the Dirichlet series of the retained product. This explains why computing the local reduction types at the omitted primes is unnecessary for this approach.
