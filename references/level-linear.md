# A linear bound in the absolute raw discriminant

This calculation uses the exponent bounds $11,5,2$ in [the first argument](level.md)
and the already supplied theorem `LevelProfile.dvd_c₄`.
It has no additional modularity or Galois hypothesis.

Let $E$ be the integral equation produced by clearing denominators, with
standard invariants $a_i,b_i,c_i,\Delta$, and put $D=|\Delta|>0$.
A prime dividing the level $N$ divides $D$. If $p^2\mid N$, then
$p\mid c_4$ as well. Indeed the local polynomial is 1 by the two
bad-prime conditions, which excludes both good and multiplicative
reduction. A unit value of $c_4$ in the raw integral equation excludes
additive reduction. The last two facts are the content of
`LevelProfile.dvd_rawSize` and `LevelProfile.dvd_c₄`.

## Common divisors of the invariants

Suppose a prime $p$ divides both $c_4$ and $\Delta$.

* For $p\ge5$, the identity $1728\Delta=c_4^3-c_6^2$ implies
  $p\mid c_6$, then $p^2\mid1728\Delta$, hence $p^2\mid\Delta$.
* At 2, use $c_4\equiv a_1^4\pmod2$ and
  $\Delta\equiv a_1^4b_8+a_3^4+a_1^3a_3^3\pmod2$.
  Thus $a_1,a_3$ are even. By definition,
  $4\mid b_2,\ 2\mid b_4,\ 4\mid b_6$.
  In the identity
  $$
  \Delta=-b_2^2b_8-8b_4^3-27b_6^2+9b_2b_4b_6
  $$
  every term is divisible by 16.
* At 3, $c_4\equiv b_2^2\pmod3$ forces $3\mid b_2$.
  Reducing the same identity for $\Delta$ gives $3\mid b_4$.
  Now $4b_8=b_2b_6-b_4^2$ gives $3\mid b_8$. All four terms are
  divisible by 27.

These congruences are valid without any minimality assumption.

## Consequences

Write $h(2)=11,\ h(3)=5$, and $h(p)=2$ otherwise. The integer
$$
 U(E)=\operatorname{rad}(D)\,
       \prod_{\substack{p\mid D\\p\mid c_4}}p^{h(p)-1}
$$
is a primitive recursive function of the integral equation. Both products
can be evaluated by a bounded scan through the primes up to $D$. Each
level prime occurs in $U(E)$, and its exponent can exceed one only if
it divides $c_4$, in which case $h(p)$ suffices. It follows that
$$
 N\mid U(E)\mid 2^{11-4}3^{5-3}D=1152D.
$$
The last divisibility is exactly the preceding common-divisor calculation
applied at primes with exponent exceeding one in $U(E)$.

If one also uses the separate [calculation at 2](level-two.md), replace
$h(2)=11$ by 8 throughout, obtaining $N\mid U(E)\mid144D$.
[SharpIntegral.lean](../lean/EffectiveBSD/Level/SharpIntegral.lean) and
[SharpLinear.lean](../lean/EffectiveBSD/Level/SharpLinear.lean) prove the bound by
$1152D$. [SharpAssembly.lean](../lean/EffectiveBSD/Level/SharpAssembly.lean) proves
the refinement by $144D$. These files prove the two divisibilities
directly, without formalizing the auxiliary radical product.
The [uniform rank algorithm](../lean/EffectiveBSD/Small/General.lean) uses the final bound $144D$.
