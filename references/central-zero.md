# Central zeros of the congruent-number curves

## Statement and scope

Let $E_d$ be $y^2=x^3-d^2x$, with $d$ a positive squarefree integer. In the Lean development the theorem **EffectiveBSD.CM.exists_central_zero_OAI** constructs an entire function $F$ agreeing with the prime-indexed Hasse–Weil Euler product on $\Re s>3/2$, with $F(1)=0$ whenever $d\equiv5,6,7\bmod 8$. The theorem **EffectiveBSD.CM.central_vanishing_OAI** gives the same zero for every entire function with this property.

The analytic argument uses complex multiplication and the Gaussian lattice. It requires no rank conjecture. The [arithmetic step](../lean/Family386/Residue.lean) uses only the lower rank inequality at order one. The Lean hypothesis is the exact [BSD.Lower statement](../lean/OAI/NumberTheory/BSD/Statement.lean) at the pinned revision. The [point and triangle equivalence](../lean/EffectiveBSD/Curve.lean), the square reduction and the valuation argument for torsion are proved in the local development. The standalone object in version 0.4.0 leaves this inequality as a hypothesis. The [combined A1 proof](../verification/a1/REPLAY.md) includes the upstream proof and applies it to this implication.

## Which ingredients came from earlier work

The [Deicyde project](https://github.com/Deicyde/diophantine-z-q/tree/498e451f0c602c018d511593813d702197048412) provides a formal calculation of the local models, the identity between CM coefficients and the Dirichlet series of the base curve, a quadratic twisting formula for all squarefree $d$, and an entire continuation constructed through shifted Gaussian theta kernels. It also provides the full functional equation for $d\equiv5\bmod8$. We ported the needed parts of this Lean 4.35 development to 4.34.1. The [source notices](../lean/A1/NOTICE.md) identify individual files.

The class-5 argument takes an odd modulus $d\equiv1\bmod4$. Extending its proof requires changing the 2-primary Fourier transform and tracking a sign from the Chinese remainder parametrization. The calculations below handle the two other negative-sign classes and connect the Dirichlet series to the exact OpenAI specification. They describe extensions of that particular source base. [HeckeCM](https://github.com/patunz/hecke-cm/blob/b0c5a551aa6965204cda9421ba3b6bb407fc8b35/HeckeCM/RootAll.lean#L245-L256) and [Morley-Smith’s formalization](https://github.com/rmorleysmith/morley-smith-formal/blob/71ccaa7aa308fc83feff80771e4016456f814f77/tau-track/TauTrack/BirchStephensCongruent/Solution.lean#L296-L325) give earlier Lean treatments of these classes.

## The characters

Write $d=e$ or $2e$ with $e$ odd. Put $M=4e$ and $N(x+iy)=x^2+y^2$. Let $u(z)$ be zero when $N(z)$ is even. Otherwise $u(z)\in\{\pm1,\pm i\}$ is the unique unit making $u(z)z\equiv1\bmod (2+2i)$. It depends only on $z\bmod4$ and satisfies $u(-z)=-u(z)$. Define
$$
 u_2(z)=
 \begin{cases}
 -u(z)&N(z)\equiv5\pmod8,\\
 u(z)&\text{otherwise}.
 \end{cases}
$$
This also depends only on $z\bmod4$ because adding 4 to an integer does not change its square modulo 8. Set $U=u$ for odd $d$ and $U=u_2$ for even $d$. The finite character on $(\mathbb Z/M)^2$ is
$$
 c(z)=\frac14\left(\frac{N(z)}{e}\right)U(z).
$$
The base-curve coefficient at a positive integer $n$ is $\frac14\sum_{N(z)=n}u(z)z$, and twisting multiplies it by $(d/n)$. If $u(z)\ne0$, then $N(z)\equiv1\bmod4$. Quadratic reciprocity gives $(e/N(z))=(N(z)/e)$. The supplementary law at 2 gives exactly the factor in $u_2$. Thus the coefficient of the curve $E_d$ is $\sum_{N(z)=n}c(z)z$. In the Lean files this argument is **weighted_jacobi** followed by **central_of_weights**.

## The Fourier factors for 6 and 7

For both classes $e\equiv3\bmod4$. Use the positive-exponent unnormalized Fourier transform with pairing $z\cdot\nu=x\nu_1+y\nu_2$. Write $z=ea+4b$ with $a\bmod4$ and $b\bmod e$. The 2-part of the character evaluates at $-a$. This gives a minus sign, since both possible functions $U$ are odd. The odd part evaluates at $4b$, whose norm contributes a harmless square. The resulting identity is
$$
 \widehat c(\nu)=-\frac14
 \left(\sum_{a\bmod4}U(a)i^{a\cdot\nu}\right)
 \left(\sum_{b\bmod e}\left(\frac{N(b)}e\right)
     \exp(2\pi i\,b\cdot\nu/e)\right).
$$
Here each sum ranges over pairs of residues. The second parenthesis equals $e(N(\nu)/e)$ by the two-dimensional odd Gauss sum from the ported source. The minus sign is the correction implemented in **fourierHat_cd_three**.

For $d\equiv7\bmod8$, the first parenthesis vanishes unless $\nu=(1+i)\mu$, and at such an index equals $4(1+i)u(\mu)$. As $(2/e)=1$, the transformed character satisfies
$$
 \widehat c((1+i)\mu)=-M(1+i)c(\mu).
$$
For $d\equiv6\bmod8$, the first parenthesis equals $4i\,u_2(\nu)$ everywhere. Hence
$$
 \widehat c(\nu)=-Mi\,c(\nu).
$$
The two finite Fourier tables are identities in the Gaussian integers. Lean checks them with kernel reduction on the sixteen residue pairs. The first table is from the earlier class-5 proof. The second is **g2EvenG_table**.

## Central vanishing

For $\Re s>3/2$, write
$$
 T_c(s)=\sum_{z\ne0}c(z)zN(z)^{-s},\qquad
 \Lambda_c(s)=M^{2s-1}\pi^{-s}\Gamma(s)T_c(s).
$$
The shifted theta construction gives an entire continuation of $\Lambda_c$. In the rotated case $\widehat c((1+i)\mu)=\kappa c(\mu)$ with zero off the rotated sublattice, the transformed Mellin series gives
$$
 \Lambda_c(2-s)=-i\kappa(1+i)2^{-s}M(M^2)^{-s}\Lambda_c(s).
$$
In the unrotated case $\widehat c(\nu)=\kappa c(\nu)$, the same calculation omits $(1+i)2^{-s}$. This latter identity is **lambdaC_two_sub_eigen**. Analytic continuation extends each equality to the center. The respective scalars there are
$$
 -i[-M(1+i)]\,(1+i)/(2M)=-1,\qquad -i(-Mi)/M=-1.
$$
Consequently $\Lambda_c(1)=0$. Since $\Gamma(1)=1$ and $M>0$, this is also a zero of the entire continuation of $T_c$. The class-5 result follows from the ported functional equation directly.

## Identifying the two specifications of the L-function

Mathlib’s number-field Dirichlet series uses the completions indexed by prime ideals. [OpenAI’s elliptic-rank statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/EllipticRank/Statement.lean) uses the product indexed by rational primes, with local polynomials computed over the standard p-adic integers. The formal proof evaluates both models. For $p\nmid2d$ they give
$$
 P_p(X)=1-(p+1-\#E_d(\mathbb F_p))X+pX^2,
$$
while for $p\mid2d$ the reduction is additive, giving $P_p=1$. The specialization includes a separate minimality argument at 2 when $d$ is even. The discriminant valuation then equals 12, so comparing it only to the bound 12 would not prove minimality.

Grouping the absolutely convergent Gaussian lattice by norm proves absolute summability of the Dirichlet coefficients on $\Re s>3/2$. Multiplicativity gives the Euler product of the subseries over prime powers. For $P_p(z)=1-a+b$ with $a=a_p z$, $b=pz^2$, $z=p^{-s}$, the terms of the corresponding good-prime subseries satisfy $f_0=1$, $f_1=a$ and $f_{k+2}=af_{k+1}-bf_k$. Summing the recurrence gives $(1-a+b)\sum f_k=1$. The same argument with $a=b=0$ covers bad primes. Thus each sum is $1/P_p(p^{-s})$, and uniqueness of the product limit proves **isLFunction_iff** for all squarefree $d$.
