# A CM route to the congruent-number decision theorem

The [local decision theorem](../lean/A3/Decide.lean) takes one external hypothesis, `OAI.NumberTheory.BSD.MainStatement`. This is the entire-function rank equality in the [pinned statement](../lean/OAI/NumberTheory/BSD/Statement.lean). Its proof implementation belongs to a separate upstream build. The local argument supplies the analytic computation and both searches. It also isolates a weaker, curve-specific hypothesis involving only the central value.

The main analytic results are [`central_enclosures` and `semidecision`](../lean/A3/Center.lean) in `EffectiveBSD.A3`. The conclusion `EffectiveBSD.computable_congruent_of_central_criterion` is a `ComputablePred` theorem in Mathlib. Theorem `computable_congruent_direct_of_bsd` specializes it without class-specific vanishing. Theorem `computable_congruent_of_bsd` uses the residue shortcut. The separate [`central_truncation` proof](../lean/A3/Tail.lean) gives the Gaussian tail bound used by the Python evaluator. See the [lattice note](lattice.md) for its integer grouping and outward rounding.

## What the analytic proof needs

Let $E_d:y^2=x^3-d^2x$. Assume for each positive squarefree $d$ the existence of an entire function $F_d$ with the specified Euler product on $\Re s>3/2$ and
$$
 d\text{ is congruent}\quad\Longleftrightarrow\quad F_d(1)=0.
$$
This follows from the BSD rank theorem together with the torsion calculation and the rational triangle correspondence. The decision algorithm has no need of a convergence rate for the analytic continuation, a root number, or an oracle deciding equality of real numbers.

The conclusion is a Turing-computable predicate on the naturals. The analytic component gives a single Turing machine producing Gaussian rationals $q_{d,k}$ with $\lVert F_d(1)-q_{d,k}\rVert\le 1/(k+1)$. The same machine is total on all $d$, with its claimed interpretation required on the squarefree ones. This uniformity matters. Pointwise existence of a computable value for every fixed $d$ would leave open the possibility of a noncomputable dependence on $d$.

## Passage from Euler products to kernels

Write $e=d$ for $d$ odd and $e=d/2$ otherwise. Put $M=4e$. For $0\le i,j<M$, use the character $c_d(i,j)=W(i,j)/4$ described in the [lattice note](lattice.md). On the half-plane of absolute convergence, the local polynomial comparison and the Gaussian point count in A1 yield the identity
$$
  F_d(s)=\sum_{(x,y)\in\mathbf Z^2\setminus\{(0,0)\}}
   c_d(x,y)(x+iy)(x^2+y^2)^{-s}.
$$
Here $c_d$ is periodic modulo $M$. This identity covers $d=1,2$ with Jacobi denominator 1. Put $a=i/M,b=j/M$, write $z=p_1+a+\mathrm i(p_2+b)$, and set
$$
 \Theta_{a,b}(t)=\sum_{p\in\mathbf Z^2}z\exp(-\pi |z|^2 t),\qquad
 G_{a,b}(s)=\int_0^\infty t^{s-1}\Theta_{a,b}(t)\,dt.
$$
The change of scale $(x,y)=M(p_1,p_2)+(i,j)$ gives
$$
 \pi^{-s}\Gamma(s)F_d(s)=M(M^2)^{-s}\sum_{i,j}c_d(i,j)G_{a,b}(s).
$$
Both sides are analytic for $\Re s>0$. By the identity theorem the formula holds there, in particular at $s=1$. The exact scale matters when the value itself is approximated. In a vanishing argument it suffices to know that the scale is nonzero.

To evaluate $G_{a,b}(1)$, split its integral at 1. On $(0,1)$ apply inversion $t=1/u$. The factor $u^{-2}$ from the Jacobian cancels the weight-two factor $u^2$ in the A1 theta transformation. The dual summand has factor $-\mathrm i\exp(2\pi\mathrm i(ap_1+bp_2))$ and unshifted lattice vector. Integrating the exponential over $(1,\infty)$ now gives
$$
 \pi G_{a,b}(1)=
 \sum_{p}R(p+a+\mathrm i b)+
 \sum_{p}(-\mathrm i)e^{2\pi\mathrm i(ap_1+bp_2)}R(p),\qquad
 R(z)=\frac{z}{|z|^2}\exp(-\pi |z|^2)
$$
with $R(0)=0$, and
$$
 F_d(1)=\frac1M\sum_{i,j} c_d(i,j)\pi G_{a,b}(1).
$$
Each individual nonzero vector contributes a constant complex multiple of a positive real function. The integral of its norm equals the norm of its integral. The geometric majorant below therefore justifies the exchange of sums and integrals.

## Uniform majorants and the effective cutoff

For $p=(x,y)\in\mathbf Z^2$ let $\ell(p)=|x|+|y|$ and $v(p)=2^{-\ell(p)}$. Then $\sum_p v(p)=9$. For $Q=|p+a+\mathrm i b|^2$ with both shifts in $[0,1)$, the inequality $|x|\le (x+a)^2+2$ and its second-coordinate analogue give $Q\ge\ell(p)-4$. Therefore
$$
 \exp(-\pi Q)\le 256\,v(p)^2.
$$
At nonzero shifted points $M^2Q$ is a positive integer. It follows that $|R|\le256 M v^2$ there, and the dual radial function satisfies the same bound with $M=1$. For any lattice function satisfying $|f|\le Bv^2$, the error of restricting the sum to $[-n,n]^2$ is at most $9B/2^n$, since one factor $v$ outside the square is bounded by $2^{-n}$. All square sums reindex into two natural ranges of length $2n+1$. An integer cutoff search on this rational tail therefore terminates uniformly.

## Constructive content of the estimates

A rational code $(p,q,r)$ denotes $(p-q)/(r+1)$. A complex code contains two such triples. Addition, negation, multiplication, powers, and bounded sums and products on these codes are computable by natural arithmetic and primitive recursion. Reciprocal of an integer uses an explicit zero branch. In particular the formula for $R$ divides only by the known integer $M^2Q$ after multiplying the numerator by $M^2$, so no general inverse of an approximate complex number is required.

A closure lemma uses an approximable family $H(x,n)$, computable nonnegative integer bounds $a(x,n),b(x,n)$, and $b>0$, with
$$
 \lVert f(x)-H(x,n)\rVert\le a(x,n)/b(x,n).
$$
If for each $x,k$ some $n$ satisfies $a(x,n)(2k+2)\le b(x,n)$, unbounded minimization on this decidable predicate supplies a *total* computable selector. Then approximating that $H$ at index $2k+1$ gives total error at most $1/(k+1)$. This derives the precision selector directly from a search on integers.

A computable integer bound $B(x)\ge\lVert f(x)\rVert$ comes from the precision-zero code and one additional unit. Products use
$$
 fg-uv=u(g-v)+(f-u)g.
$$
For powers, if $D\ge1$ bounds both norms,
$$
  \lVert x^n-y^n\rVert\le nD^n\lVert x-y\rVert.
$$
A sum of $n$ terms uses index $n(k+1)$ on each summand. Together these give effective closure under variable finite sums and the arithmetic required here.

Leibniz's alternating series for $\pi/4$ after $2n$ terms has error at most $1/(4n+1)$. For $\exp(f(x))$, stop its Taylor polynomial just before degree $N=2B(x)+n$. Since $\lVert f(x)\rVert/(N+1)\le1/2$, the tail has norm at most $2B(x)^N/N!$. This rational bound tends to zero for each fixed input, so the preceding selector applies. Finally the finite character needs only a table modulo four and a product over prime divisors of the squarefree Jacobi denominator. Primality and square tests here are bounded natural searches.

## Separation from zero and the decision procedure

At stage $k$, compare the absolute real and imaginary parts of $q_{d,k}$ against $1/(k+1)$. This requires only integer cross-multiplication. A strict excess in either coordinate proves $F_d(1)\ne0$. If both coordinates remain within the threshold, then
$$
 \lVert F_d(1)\rVert\le \frac{3}{k+1}.
$$
For a nonzero value this is impossible for every $k$. Hence the computable test has a successful stage precisely when $F_d(1)\ne0$.

For arbitrary $n>0$, replace $n$ on the analytic side by its positive squarefree part. A separate search enumerates rational triangles of area $n$. Under the central criterion the two tests are complementary, and dovetailing them decides congruence. Zero is handled immediately. The argument works for all six squarefree residue classes modulo eight, even when no preliminary sign shortcut is used. It involves no identification of Tunnell coefficients with central values.
