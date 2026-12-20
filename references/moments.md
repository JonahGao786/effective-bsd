# Rank from good traces and an integral discriminant

The program [moments.py](../algorithms/moments.py) takes rational
Weierstrass coefficients in the order $a_1,a_2,a_3,a_4,a_6$. It never
calls a conductor, minimal model, root number or bad trace routine. It
uses the classical modularity theorem including the level and Fricke
functional equation in the **proof** of the error bounds. The only
Family 386 input to the rank interpretation is the rank equality (R).
The quadrature can also be used without (R).

## Removing factors

Use the least positive integer $u$ with $u^i a_i\in\mathbb Z$ for all
five indices. For each prime this takes the maximum of the five
denominator exponents divided by the corresponding weights and rounded
up. Scaling the coordinates by $u^2,u^3$ gives the integral curve. Put
$D=|\Delta_{\rm raw}|>0$. Write $a_n(E)$ for the Dirichlet coefficients
of the Hasse–Weil function and $b_n$ for those retained when $(n,D)=1$,
zero otherwise. For a retained prime we can count points on the given
integral equation modulo $p$. For $p\mid n$, with $n$ retained,
$$
 b_n=b_p b_{n/p}-p b_{n/p^2}
$$
when $p^2\mid n$, omitting the second term otherwise. All factorizations
and point counts here use finite trials.

Write $P_p(X)$ for the denominator polynomial of a local factor.
On $\Re s>3$ we have
$$
 L_D(s)=\sum b_n n^{-s}
       =L(E,s)\prod_{p\mid D}P_p(p^{-s}).
$$
At $s=1$ the extra factors are positive. At a good prime the value is
$\#\widetilde E(\mathbb F_p)/p$. At a bad prime it is $1$ or
$1\pm1/p$. Hence the order at one is unchanged, including when this
model omits primes of good reduction. If $g$ and $g_D$ denote the
exponential series with terms $a_n(E)e^{-2\pi nz}$ and $b_ne^{-2\pi nz}$
respectively, then
$$
 J_k=\int_0^\infty g_D(t)(\log t)^k\,dt
   =\left.\frac{d^k}{ds^k}\big((2\pi)^{-s}\Gamma(s)L_D(s)\big)\right|_{s=1}.
$$
Termwise integration on $\Re s>3$, analytic continuation and
differentiation are justified by the bounds below. Absolute convergence
on compact subsets holds for the differentiated integrals. Thus the
first nonzero moment has index $\operatorname{ord}_{s=1} L(E,s)$.

## A simultaneous bound for the dilations

Expand the finite product as $\sum_d c_d d^{-s}$. Thus
$g_D(z)=\sum_d c_d g(dz)$ by absolute convergence and comparison of
Dirichlet coefficients. There are at most $3^{\omega(D)}$ summands and
$|c_d|\le d$ by the local trace bounds. Write $N$ for the conductor.
The useful bound is
$$
 Nd\mid Q,\qquad Q=\operatorname{lcm}(D,\operatorname{rad}(D)^2)
$$
for each nonzero summand. Outside $D$ the model has good reduction. At
a prime dividing $D$ the conductor exponent plus the polynomial degree
is $0+2$ for good reduction and $1+1$ for multiplicative reduction.
For additive reduction the degree is zero and Ogg's formula bounds the
exponent by $v_p(D)$. Neither the $c_d$ nor $N$ are needed as data.

For $v=\Re z>0$, either exponential series is bounded in modulus by
$144v^{-4}e^{-5v}$. Indeed $|a_n(E)|\le n^2$, $2\pi>6$ and
$$
 n^2e^{-nv}\le\frac{24}{n^2v^4}
 \le\frac{144}{v^4}\left(\frac1{n+1}-\frac1{n+2}\right).
$$
Retaining $e^{-5nv}$ also bounds the tail after $m$ by
$144v^{-4}e^{-5(m+1)v}/(m+1)$.

Put $z=e^{x+iy}$, $C=\cos y>0$, $H=144\cdot 3^{\omega(D)}Q^3$.
Fricke gives $|g(1/(Ndz))|=Nd^2 e^{2x}|g(dz)|$ in the right
half-plane. Apply the direct bound at real part $Ce^{-x}/(Nd)$ and
multiply by $|c_d|\le d$. The resulting constant per term is at most
$144(Nd)^3$. Hence
$$
 |g_D(z)|\le H C^{-4}e^{2x}\exp(-5Ce^{-x}/Q),\qquad
 |g_D(z)|\le 144 C^{-4} e^{-4x}\exp(-5Ce^x).
$$

## The mesh and its two tails

The integral of $W(w)=w^k e^w g_D(e^w)$ along the real axis is $J_k$.
The function is holomorphic for $|\Im w|<\pi/2$. In the closed strip
$|y|\le 1$ we have $C\ge1/2$ and
$|x+iy|^k\le(|x|+1)^k\le 3k!e^{|x|}$. Thus
$|W(x+iy)|$ is bounded by $48 k! H e^{2x}$ on the left and
$48 k!\,144 e^{-2x}$ on the right. It decays uniformly, with horizontal
integrals of its absolute value bounded by $24 k!(H+144)$.

Apply [Trefethen and Weideman, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/sirev56-3_385.pdf#page=15)
with strip half-width one and spacing $1/q$. The infinite trapezoidal
sum differs from the integral by at most
$$
 \frac{48 k!(H+144)}{e^{2\pi q}-1}
 \le \frac{48 k!(H+144)}{2^{8q}-1}.
$$
Here $e^{7/10}>2$ follows already from the first four Taylor terms.
For requested width $2^{-h}$ put $b=h+6$, $\varepsilon=2^{-b}$.
Taking $q=\lceil(b+\operatorname{bitlength}(48k!(H+144)))/8\rceil$
makes this error at most $\varepsilon$.

On either real half-line let $u=|x|$. Use $(F,S)=(H,Q)$ on the left
and $(144,1)$ on the right. A decreasing majorant for $|W|$ is
$k!F e^{-2u}\exp(-5e^u/S)$. The omitted sum with weights $1/q$
past index $J$ in that direction is bounded by the integral of this
majorant from $J/q$ to infinity. For $0<T\le e^{J/q}$ this costs at most
$$
 \frac{k! F}{2T^2}\,2^{-\lfloor 7T/S\rfloor}.
$$
Indeed $7\log 2<5$. Set
$$
 l=\sum_{i=0}^4\frac1{i!q^i},\qquad r=l+\frac1{100q^5}.
$$
Then $1<l\le e^{1/q}\le r$, since from the first omitted Taylor term
the successive ratio is at most $1/6$. Search in each direction using
$T=l^J$ until its tail costs at most $\varepsilon$. These searches
terminate by geometric growth.

## Node evaluation and rounding

Let $L$ be the total number of retained nodes. At $x=j/q$ put
$t=l^j$ for $j\ge0$ and $t=r^j$ for $j<0$. Then $0<t\le e^x$.
After multiplying the Fourier tail by $|x|^k e^x/q$, its contribution
at this node is at most
$$
 \frac{144 |x|^k}{q t^3(m+1)}
 \,2^{-\lfloor 7(m+1)t\rfloor}.
$$
Choose the least $m\ge0$ making this at most $\varepsilon/L$, by
doubling and bisection. Here $0^0=1$. The test is monotone and
eventually succeeds. This completes all choices of the finite sum
before any numerical working precision is selected.

Evaluate the finite sum with [outward dyadic arithmetic](analytic.md),
using Machin's identity, reduced exponential series, reciprocals and
Horner evaluation. Increase precision if a denominator interval touches
zero. Widen by $4\varepsilon$ on each side for the mesh, the two tails
and the total Fourier error. Round outward to multiples of
$\varepsilon$. Double working precision until the width is at most
$64\varepsilon=2^{-h}$. The finite expression is fixed and its exact
denominators are positive. Thus its evaluation widths tend to zero,
while widening and final rounding add at most $10\varepsilon$. The
precision loop terminates.

## The certificate

The lower bound uses [rational division by two](point-codes.md).
At stage $s$ the short equation is searched up to $x$-height $2^s$.
Each pair $P,-P$ represents the same class. Retain a point if adjoining
it keeps all classes independent modulo doubling. For $m$ independent
classes and $T=\#E(\mathbb Q)[2]$ let $k=\max(0,m-\log_2 T)$. Request
$J_k$ at accuracy $h=8+2s$. An interval excluding zero proves the upper
bound $k$ by (R). The finitely many classes eventually span, so $k$
stabilizes at the rank. That moment is nonzero, hence the search halts.
The verifier recomputes the model, omitted primes, torsion, witness
classes and enclosure. It needs no record of the earlier stages.

Run from the repository root.

~~~console
python -B -m algorithms.moments 0 -1 1 0 0
python -B -m algorithms.moments --order 1 --bits 8 0 0 1 -1 0
python -B -m algorithms.moments --verify verification/examples/moment37.json
python -B -m unittest discover -s tests -p test_moments.py -v
~~~

[Tests](../tests/test_moments.py) include an independent comparison with
the signed-level method through order six. These tests provide numerical
cross-checks. The proofs here concern the algorithm, and the Python
implementation is outside the Lean audit.
