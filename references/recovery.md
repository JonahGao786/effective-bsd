# Recovering the omitted Euler factors from good traces

**Input.** Let $E/\mathbf Q$ be an elliptic curve. We are given a finite set $S$ of primes containing every prime of bad reduction and an oracle for $a_p=p+1-\#E(\mathbf F_p)$ outside $S$. The promise concerns a single curve. A model, the reduction types at $S$, the conductor $N$ and the sign $w$ of the completed functional equation are all optional. At an omitted prime write $P_p(X)$ for the inverse Euler factor, with constant term one.

**Conclusion.** A finite, explicit initial segment of the good traces suffices to compute $N$, $w$ and every $P_p$ for $p\in S$. One algorithm rounds a single scaled evaluation of an incomplete Fourier series. A second uses several evaluations and often needs substantially fewer terms. Both use modularity. Neither uses BSD or strong multiplicity one. The results concern Euler factors. They need not recover the Kodaira symbols, local root numbers or a distinguished integral model.

For a supplied model, clearing weighted denominators and taking $S$ to contain all divisors of the resulting discriminant gives the required interface. An omitted prime can have good reduction, even with trace zero.

## 1. A common level

Put $R=\prod_{p\in S}p$, $P=\max(S\cup\{1\})$ and

$$
M=\prod_{p\in S}p^{\deg P_p},\qquad U=\operatorname{rad}M.
$$

Here $M$ and $U$ are initially unknown. Use any positive $Q$ with $R^2\mid NM\mid Q$, supported on $S$. For example take

$$
Q=R^2\, 2^{6[2\in S]}\,3^{3[3\in S]}.
$$

Indeed, at an omitted good or multiplicative prime, the sum of the conductor exponent and the degree is two. At an additive prime the degree is zero and the conductor exponent lies between two and $2+6v_p(2)+3v_p(3)$. These are classical local bounds, recorded for instance in [Sutherland, slide 18](https://ocw.mit.edu/courses/18-783-elliptic-curves-spring-2021/17d693389d2ad0a5e0627da111a08428_MIT18_783S21_Slides24.pdf#page=18). If an integral equation of absolute discriminant $D$ is supplied and all its prime divisors lie in $S$, one can replace this $Q$ by $\gcd(Q,\operatorname{lcm}(D,R^2))$ using the conductor-discriminant inequality. In either case $W=Q/R^2$ divides 1728.

## 2. Reversing the omitted factors

Let $a_n$ be the full coefficients with $a_1=1$, and $b_n=a_n$ for $(n,R)=1$, zero otherwise. Multiplicativity and the good recurrence compute the $b_n$ from the given prime traces. Define

$$
G(t)=t\sum_{n\ge1}a_n e^{-2\pi nt},\qquad
F(t)=t\sum_{n\ge1}b_n e^{-2\pi nt}.
$$

With the completed-function sign convention modularity gives $G(1/(Nt))=wG(t)$. In weight two the eigenvalue of the usual Fricke slash operator is $-w$. Write

$$
\prod_{p\in S}P_p(p^{-s})=\sum_{d\mid M}c_d d^{-s},
\qquad |c_M|=M/U,\qquad \delta=w\,\operatorname{sgn}(c_M).
$$

Finite convolution gives $F(t)=\sum_{d\mid M}(c_d/d)G(dt)$. Apply the functional equation to each summand and change variables to $k=M/d$. This gives

$$
\begin{aligned}
F(1/(NMy))&=w\sum_{d\mid M}\frac{c_d}{d}G(My/d)\\
&=\frac{wy}{M}\sum_{k\mid M}k^2c_{M/k}
       \sum_{j\ge1}a_j e^{-2\pi kjy}\\
&=\frac{\delta y}{U}\sum_{n\ge1}B_n e^{-2\pi ny},\qquad
B_n=\sum_{k\mid\gcd(n,M)}\frac{k^2c_{M/k}}{c_M}a_{n/k}.
\end{aligned}
$$

All sums converge absolutely by the elementary bounds below.

The function $k\mapsto k^2 c_{M/k}/c_M$ on divisors of $M$, extended by zero, is multiplicative. The factor at $p^j$ is obtained by reversing the local polynomial, normalizing its leading coefficient and multiplying by $p^{2j}$. At an omitted good prime the two positive-degree terms are $-pa_p,p^3$. At an omitted multiplicative prime the only such term is $-p^2a_p$. These integers prove that $B$ is integral and multiplicative. Its value at one is one. At indices coprime to $U$ it equals $b_n$.

| Omitted prime $p$ | $P_p(X)$ | $B_p$ | $B_{p^2}$ |
| --- | --- | --- | --- |
| Good | $1-a_pX+pX^2$ | $(1-p)a_p$ | $(p-1)(p(p+1)-a_p^2)$ |
| Multiplicative | $1-a_pX$, $a_p=\pm1$ | $(1-p^2)a_p$ | $1-p^2$ |
| Additive | $1$ | $0$ | $0$ |

Both $|a_n|$ and $|B_n|$ are at most $n^2$. Indeed $|a_p|\le p$ follows from at most two ordinates for each abscissa and a single point at infinity, also in characteristics two and three. At a good prime the two initial bounds follow from the table or from $a_{p^2}=a_p^2-p$. The numerator of the local series for $B$ has degree at most two, so from $j=3$ the usual recurrence bounds the absolute value at $p^j$ by $p\,p^{2j-2}+p\,p^{2j-4}\le p^{2j}$. Multiplicative primes have $B_{p^j}=(1-p^2)a_p^j$ for $j>0$, and additive primes contribute zero. Multiplicativity finishes the estimates.

## 3. Which coefficients suffice?

Set $r=Q/(NM)$ and substitute $y=rt$. The following transformed function is computable from the input.

$$
H(t)=\frac{R}{t}F(1/(Qt))=\sum_{k\ge1}C_ke^{-2\pi kt},
\qquad C_{rn}=\delta\frac{rR}{U}B_n,
\qquad C_k=0\quad(r\nmid k).
$$

All $C_k$ are integers and $|C_k|\le R k^2$. The first nonzero index is $r$. Its coefficient gives $U=rR/|C_r|$ and $\delta=\operatorname{sgn}C_r$. This step distinguishes good reduction with zero trace from additive reduction. If $p\in S$ and $p\nmid U$, set $P_p=1$. For $p\mid U$ read $B_p=C_{rp}/C_r$. When $|B_p|=p^2-1$ the reduction is multiplicative. The alternative is good since its bound $p(p-1)$ is strictly smaller. Invert the corresponding formula in the table. Finally calculate $M$, then $N=Q/(rM)$ and $w=\delta\,\operatorname{sgn}c_M$.

As $r\mid W$, the first $L=WP$ coefficients suffice. The same proof works with any larger $L$.

## 4. A predetermined cutoff and one rounding

Take the least $b\ge1$ with $T=2^b>64R(L+1)^2$ and put $t=(\log T)/(2\pi)$. Then

$$
\left|T^LH(t)-\sum_{j=1}^LC_jT^{L-j}\right|
 \le R(L+1)^2\sum_{i\ge1}i^2 T^{-i}<1/16.
$$

Indeed $(L+i)\le (L+1)i$ and the sum is $T^{-1}(1+T^{-1})/(1-T^{-1})^3<4/T$. Since $|C_j|<T/2$ for $j\le L$, the integer on the left determines the digits by successive centered remainders in base $T$. Equivalently, rounding $T^j H(t)$ gives each length-$j$ prefix. The same one high-precision sample gives all these rounded prefixes by division and rounding, starting from an approximation to the real value with scaled error at most $1/8$.

To compute the sample, write

$$
H(t)=\frac{R}{Qt^2}\sum_{n\ge1}b_n e^{-2\pi n/(Qt)}.
$$

The inequalities $b/16<t<b/8$ give upper bounds $A=256R/(Qb^2)$ for the prefactor and $e^{-x}$ for the ratio, where $x=48/(Qb)$. Set $q=1/(1+x)$ and $C=(1+q)/(1-q)^3$. Choose $J$ by doubling until

$$
A(J+1)^2 C\,2^{-\lfloor x(J+1)\rfloor}\le2^{-bL-4}.
$$

This bound on the tail follows from $J+1+j\le(J+1)(1+j)$ and $e^{-x}\le q$, using $e^{-x(J+1)}\le2^{-\lfloor x(J+1)\rfloor}$ for the first term. It eventually holds by exponential decay. The implementation shrinks the successful bound by bisection, always preserving a valid upper endpoint. Round the scaled finite sum using outward intervals widened by $1/8$ for the two tails combined. The enlarged interval contains the desired integer and eventually has length less than one as the working precision doubles. The routines in [enclosure.py](../algorithms/enclosure.py) give convergent intervals for $\log 2$, $\pi$, reciprocals, exponentials and the finite Horner sum. All reciprocal operands have positive limits. Thus the precision search terminates for good input.

For an explicit size estimate let $V=bL+\lceil\log_2(64R)\rceil+5\lceil\log_2(1+Qb)\rceil+1$. At $J+1=QbV$ the exponent is $48V$, $C\le2(1+Qb)^3$ and $V^2\le2^{2V}$. Substitution gives the required bound, which continues to hold for larger $J$ by monotonicity of $u^2 2^{-xu}$ for $xu\ge48$, allowing a factor of two for the floor. In particular $J=O(R^2P\log^2(2R))$ for the displayed choices of $Q$. This bounds the requested trace indices. It gives no polynomial time bound in the bit length of the input.

**Comparison with the Sturm bound.** The incomplete form is a linear combination of level-$N$ dilations with $Nd\mid Q$. It belongs to $S_2(\Gamma_0(Q))$. A classical bound thus gives uniqueness already from coefficients up to $\lfloor (Q/6)\prod_{p\mid Q}(1+1/p)\rfloor$. See [Agashe and Stein](https://wstein.org/papers/generating_hecke/generating_hecke.pdf). One may also compute in the finite-dimensional space of modular forms. The larger bound above is for an explicit algorithm using just elementary series evaluations after the modular transformation.

## 5. An adaptive algorithm

The first step finds $r,U,\delta$. Enumerate $r\mid W$, signs $\delta=\pm1$, and squarefree $U\mid R$ with $v_p(Q/r)=2$ for every $p\mid U$. By §2 the true triple satisfies

$$
\left|U F(1/(Qt))-\delta F(rt)\right|
 \le rt\sum_{p\mid U}p^2\frac{v_p(1+v_p)}{(1-v_p)^3},
\qquad
v_p=\min\big(2^{-\lfloor8prt\rfloor},(1+6prt)^{-1}\big).
$$

Here $v_p$ inside the sum denotes a real bound for $e^{-2\pi prt}$. Indeed the difference of coefficients $B_n-b_n$ vanishes away from multiples of active primes (those dividing $U$), and $b_n=0$ at each such multiple. Summing $|B_n|\le n^2$ over these multiples proves the estimate. The elementary inequalities $\log 2<3/4$ and $2\pi>6$ justify the bound on the ratio.

Start at $t=1/(W\min S)$, taking $\min S=1$ if empty, and double $t$. At each step enclose both scaled functions to width at most $2^{-h}$ with $h=12+\operatorname{bitlength}(R)+12(1+\lfloor Wt\rfloor)$. Discard candidates whose intervals violate the inequality. No true candidate can be discarded. The right side is $O(t e^{-16(\log 2)rt})=o(t e^{-2\pi rt})$. If the candidate $r$ differs from the true $r_0$, the difference on the left has a nonzero leading term at the slower of the two rates $r,r_0$. If the rates agree it still has a nonzero leading term unless $U\delta_0/U_0=\delta$. The approximating widths, even after multiplication by $U$, are $o(t e^{-2\pi Wt})$. Thus every false triple is discarded eventually.

Put $K=Q/r=NM$. Once the leading data are known, recover one factor at a time. Write $p$ for the smallest active prime and $d=\min(p,q-p)$ with $q$ the next active prime, or $d=p$ if there is no next prime. Choose an integer $\tau\ge1$ with

$$
8\left(5p^2+2\sum_{q>p,\ q\mid U}q^2\right)<2^{8\tau},
\qquad t=\tau/d.
$$

Then

$$
\left|\frac{\delta U F(1/(Kt))-F(t)}{t e^{-2\pi pt}}-B_p\right|<1/8.
$$

To see this, the first possible difference is the term at $p$. For $v=2^{-8\tau}\le1/256$ the higher multiples of $p$ cost at most $p^2\sum_{j\ge2}j^2v^{j-1}\le5p^2v$. The multiples of any larger active $q$ cost at most $q^2\sum_{j\ge1}j^2v^j\le2q^2v$, since $jq-p\ge jd$. These bounds give the assertion. Enclose the quotient, widen by $1/8$ and double the working precision until a unique integer remains. The denominator is positive, so the search terminates.

Divide the incomplete Dirichlet series by the recovered $P_p(p^{-s})$ using its coefficient recurrence. Remove $p$ from the omitted set, divide $U$ by $p$, divide $K$ by $p^{\deg P_p}$ and multiply $\delta$ by the sign of the leading coefficient of $P_p$. These are the correct parameters for the remaining omission. The transformation in §2 holds equally for a subset of primes, since it is an identity for arbitrary finite deletions from the full series. In particular, primes of known multiplicative reduction can now occur in both series. The new coefficient oracle still reads only the original input and the recovered factors. When no active primes remain, $K=N$ and $\delta=w$.

## 6. Prior work and scope

Recovery of conductor, sign and missing Euler factors through functional equations has a substantial history. [Dokchitser, §7](https://arxiv.org/pdf/math/0207280#page=16) considers unknown invariants and approximate linear systems. [Booker, §5](https://people.maths.bris.ac.uk/~maarb/public/papers/modularity.pdf#page=40) uses the dilations of a partial series and regression. [Bradshaw, §6.2](https://www.sagemath.org/files/thesis/bradshaw-thesis-2010.pdf#page=57) describes rigorous selection among finitely many possibilities. [Booker, Sijsling, Sutherland, Voight and Yasaki, §5.2](https://arxiv.org/pdf/1602.03715#page=9) carry this out for genus-two data under their stated analytic assumptions and discuss uniqueness by multiplicity one.

For the Fricke action on oldforms, [Zywina, Lemma 4.5](https://arxiv.org/pdf/2001.07270#page=13) gives the divisor reversal used in §2. Sections 4.8–5 of the same paper also use arithmetic bounds to recover an exact matrix from approximations.

The particular derivation here uses the leading multiplier to detect all positive-degree factors, the reversed coefficient at each active prime to identify its polynomial, and a single finite-precision sample or an adaptive sequence of samples to recover those integers. Signed-base decoding itself is the classical idea of Kronecker substitution. The infinite tail and the error in evaluating the retained series both require explicit bounds. We make no priority claim for functional-equation recovery or for the individual techniques.

## 7. Reproducible examples

```console
python -B -m algorithms.recovery --packed 0 -1 1 0 0
python -B -m algorithms.recovery --omit 2 0 0 1 0 -7
python -B -m algorithms.recovery --omit 3 0 0 0 -1 0
python -B -m algorithms.recovery --cutoff --omit 2 0 0 1 0 -7
```

The first command recovers conductor 11, sign $+1$, and $1-X$ at 11. The second gives conductor 27, sign $+1$, the good polynomial $1+2X^2$ at 2 and the constant polynomial $1$ at 3. The third gives conductor 32 with $1$ at 2 and $1+3X^2$ at 3. Polynomial coefficients appear in ascending order. The final command prints the planned cutoff without expanding the series.

For direct use with a trace oracle, pass `GoodTraces(S, trace)` to `recover` or `packed`. Only primes outside $S$ are requested. The [tests](../tests/test_recovery.py) include an independent oracle for conductor 11 using Euler's pentagonal identity for the eta product, with no model supplied. The packed procedure requests no prime above 9,942 for this example. The adaptive procedure uses only primes below 300. Arithmetic on a finite computer is subject to time and memory limits. The input promise is essential. The routines do not certify the existence of a curve with arbitrary oracle responses.
