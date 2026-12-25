# An elementary bound for the Fricke level from the full Euler expansion

The [rank proof](rank-lean.md) needs a computable upper bound on a level whose existence is furnished by modularity. This first argument gives exponent bounds at every prime. The [refinement at two](level-two.md) and the [integral calculation](level-linear.md) yield $N\mid144D$, where $D$ is the absolute discriminant after clearing denominators. See [Assembly](../lean/EffectiveBSD/Level/Assembly.lean) and [SharpAssembly](../lean/EffectiveBSD/Level/SharpAssembly.lean) for the precise hypotheses and conclusions.

## Statement and inputs

Suppose $A$ is an Atlas and $A$ satisfies StrongAt at level $N$.
Then
$$
 v_p(N)\le
 \begin{cases}
 11& p=2,\\
 5& p=3,\\
 2& p\ge5 .
 \end{cases}
$$
In particular, if $D>0$ and every prime at which $A$ is bad divides
$D$, then $N\mid D^{11}$ and $N\mid 13824D^2$. The bound is
deliberately loose at 2. Its use is to bound a search or give a uniform
majorant for the Mellin integral.

Write $a_n=A.\mathrm{coeff}(n)$, $t_q=A.\mathrm{trace}(q)$ and
$\delta_q=A.\mathrm{det}(q)$ for a prime $q$. These quantities are
integers, $a_0=0,\ a_1=1$, and $\delta_q=q$ at good primes and is zero
at bad primes. By the Euler recursion, for **every** prime $q$ and every
$n\ge0$,
$$
 a_{qn}=t_q a_n-\mathbf1_{q\mid n}\,\delta_q a_{n/q}.
 \tag{1}
$$
A term containing $n/q$ is used only when $q\mid n$. These identities
follow from the definition by prime powers and multiplicativity.
They are formalized as the coefficient lemmas in XL.Classic.Notes.

The four parts of StrongAt supply the following data.

* The level is positive.
* A prime is good exactly when $v_q(N)=0$.
* At a bad prime its trace is nonzero exactly when $v_q(N)=1$.
  Thus $p^2\mid N$ forces $t_p=\delta_p=0$. By (1), $a_{pn}=0$
  for all $n$.
* There is a weight-two cusp form $f$ invariant under $\Gamma_0(N)$
  with the indicated expansion at infinity and Fricke eigenvalue
  $\epsilon=\pm1$.

We use the classical q-expansion Galois theorem at the cusps, in the form
of the pinned QGalois.cusp theorem. The exact convention and its use are
given below. No minimality, multiplicity-one theorem, conductor formula,
or Galois representation associated to $f$ occurs in this proof.

## Conventions and lower translates

All matrices act on the right by the weight-two slash
$$
 (f|g)(z)=\det(g)(cz+d)^{-2}f\left(\frac{az+b}{cz+d}\right),
 \qquad g=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{GL}_2^+(\mathbf Q).
$$
Thus $(f|g)|h=f|(gh)$. Put $e(z)=\exp(2\pi i z)$ and
$$
 U(r)=\begin{pmatrix}1&r\\0&1\end{pmatrix},\qquad
 L(v)=\begin{pmatrix}1&0\\v&1\end{pmatrix},\qquad
 W=\begin{pmatrix}0&-1\\N&0\end{pmatrix}.
$$
In particular $f|U(r)(z)=f(z+r)$, $f|W(z)=f(-1/(Nz))/(Nz^2)$,
$f|W=\epsilon f$ and $f(z)=\sum_{n\ge0}a_n e(nz)$.
These are exactly the normalizations of StrongAt.cusp.

Fix a prime $p$, an integer $k\ge1$, and assume $m^3\mid N$ for
$m=p^k$. Write $N=Tm$. Then $m^2\mid T$ and $N\mid T^2$.
For an integer $x\ge0$, let
$$
 g_x=f|L(Tx),\qquad g_x(z)=\sum_{n\ge0} b_n(x)e(nz).
$$
This width-one expansion exists because $g_x$ is a cusp form on
$\Gamma_1(N)$. Indeed for $\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)
\in\Gamma_1(N)$, the lower left entry of
$L(Tx)\gamma L(-Tx)$ is $c+Tx(a-d)-(Tx)^2b$, divisible by $N$.
Cuspidality is preserved by the rational slash. Also $g_x=g_y$ whenever
$x\equiv y\bmod m$, since $L(T(x-y))\in\Gamma_0(N)$.
The same periodicity holds for the coefficients.

## The prime Hecke relation at every translate

For a prime $q$, with **no restriction** relative to $p$ or $N$,
put
$$
 B_{q,b}=\begin{pmatrix}1&b\\0&q\end{pmatrix},
 \qquad R_q=\begin{pmatrix}q&0\\0&1\end{pmatrix}.
$$
Equation (1) gives the identity of functions
$$
 \sum_{b=0}^{q-1}f|B_{q,b}+\frac{\delta_q}{q}\,f|R_q=t_q f .
 \tag{2}
$$
Indeed $f|B_{q,b}(z)=q^{-1}f((z+b)/q)$, so summing over $b$
selects multiples of $q$ with coefficient $a_{qn}$ at index $n$.
Also $f|R_q(z)=qf(qz)$. At bad primes the diagonal summand is zero.

For the lower translation by $qx$, the matrix identities are
$$
 B_{q,b}L(Tqx)=\gamma L(Tq^2x)B_{q,b},\qquad
 R_q L(Tqx)=L(Tx)R_q.
$$
Writing $t=Tx$, the first correction is
$$
 \gamma=\begin{pmatrix}
 1+bqt+(bqt)^2&-b^2t\\
 bq^3t^2&1-bqt
 \end{pmatrix}.
$$
It is integral of determinant 1 and belongs to $\Gamma_0(N)$, since
$N\mid T^2$. No permutation of representatives, invertibility of $q$
modulo $N$, or coefficient formula for Hecke operators on auxiliary
spaces is needed. Applying the slash by $L(Tqx)$ to (2) and reading
width-one coefficients gives
$$
 b_{qn}(q^2 x)=t_q b_n(qx)-
       \mathbf1_{q\mid n}\delta_q b_{n/q}(x).
 \tag{3}
$$

For all $n\ge1$ and $x\ge0$, it follows that
$$
 b_n(n^2 x)=a_n b_1(nx).
 \tag{4}
$$
For $n=1$ this uses $a_1=1$. For the induction step from smaller
indices to $qn$, substitute $n^2 x$ for $x$ in (3). The first term
uses (4) at $n$ with argument $qx$. If $q\mid n$, the second uses
(4) at $n/q$ with argument $q^2x$. Both give the common factor
$b_1(qnx)$, and (1) gives its multiplier $a_{qn}$.

## A primitive character from one residue class

For a width-one expansion let
$$
 P h=\frac1m\sum_{j=0}^{m-1} e(-j/m)\,h|U(j/m).
$$
This retains precisely the indices $n\equiv1\bmod m$. In particular
$P f\ne0$ by its coefficient at one. For these indices (4) and
periodicity give $b_n(x)=a_n b_1(x)$, so
$$
 P g_x=b_1(x)P f.
 \tag{5}
$$
The translation $U(j/m)$ and the lower translation $L(Tx)$ commute
on $f$. More precisely, for $r=j/m$ and $v=Tx$,
$$
 U(r)L(v)U(-r)L(-v)=
 \begin{pmatrix}
 1+rv+(rv)^2 & -r^2v\\
 rv^2 & 1-rv
 \end{pmatrix}\in\Gamma_0(N).
$$
All entries are integral by $m^2\mid T$, and $rv^2$ is divisible by
$N=Tm$ for the same reason. Consequently
$(P f)|L(Tx)=P g_x$. Applying this and (5) successively at parameters
$x,y$ shows $b_1(x+y)=b_1(x)b_1(y)$. Thus
$b_1(x)=\zeta^x$, where $\zeta=b_1(1)$ and $\zeta^m=1$.

We claim that this root has exact order $m$. Set $s=m/p$.
Since $p^2\mid N$, the expansion of $f|W=\epsilon f$ is supported
off multiples of $p$. Hence
$$
 \left(\sum_{j=0}^{p-1}g_{sj}\right)\bigg|W
 =\sum_{j=0}^{p-1}(f|W)|U(-j/p)=0,
$$
by $L(Tsj)W=W U(-j/p)$ and finite additive orthogonality.
The slash by $W$ is invertible, so the coefficient at one gives
$\sum_{j=0}^{p-1}\zeta^{sj}=0$. In particular $\zeta^s\ne1$.
Every proper divisor of the prime power $m$ divides $s$, proving
the claim.

## The Galois obstruction

We use the q-expansion theorem for $\Gamma_1(N)$ as follows. Given a
cusp form $h$, a field automorphism $\sigma$ of $\mathbf C$, and
its character $u\in(\mathbf Z/N)^\times$ on $N$-th roots of unity,
there is a cusp form $h^\sigma$ with coefficientwise conjugate expansion
at infinity. For integral determinant-one matrices $\gamma,\delta$
satisfying
$$
 \gamma\,\operatorname{diag}(1,u)\equiv
 \operatorname{diag}(1,u)\,\delta\pmod N,
$$
the **width-$N$** coefficients of $h^\sigma|\delta$ are the
$\sigma$-images of those of $h|\gamma$. This is precisely the
[QGalois.cusp interface](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/QGalois.lean)
proved by [MCurve.assemblyStepQGalois](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/MCurveGalois.lean)
using [Weighted.assemblyStep](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/WeightedProof.lean).
It makes no continuity assumption on $\sigma$.

Apply it to $h=f$, viewed at $\Gamma_1(N)$. As all $a_n$ are
integers, the expansion at infinity gives $f^\sigma=f$.
Use a nonnegative representative $u_0$ of $u$, and take
$\gamma=L(Tu_0)$, $\delta=L(T)$. The displayed matrix congruence
holds. The width-$N$ coefficient of index $N$ in each of these
width-one expansions is its ordinary coefficient of index one, since
$e(z)=e(z/N)^N$. Therefore
$$
 \zeta=b_1(1)=\sigma\bigl(b_1(u_0)\bigr)
       =\sigma(\zeta^{u_0})=\sigma^2(\zeta).
$$
The last step uses $m\mid N$, hence $\zeta^N=1$.
In particular this argument never applies a field automorphism
termwise to the values of a convergent infinite complex sum.

For every $r\ge1$ coprime to $m$, an automorphism of $\mathbf C$
takes $\zeta$ to $\zeta^r$. Indeed these primitive roots have
the same irreducible cyclotomic polynomial over $\mathbf Q$.
The embedding of $\mathbf Q(\zeta)$ extends to an automorphism of
$\mathbf C$ by extension across a transcendence basis and algebraic
closure. Thus $\zeta^{r^2}=\zeta$, giving $m\mid r^2-1$.

For odd $p$, take $r=2$, giving $p^k\mid3$. This excludes $k=1$
if $p\ge5$ and $k=2$ if $p=3$. For $p=2$, take $r=3$, giving
$2^k\mid8$, excluding $k=4$. Recalling $m^3\mid N$, these
exclusions give the stated exponent bounds. Finally every prime
dividing $N$ is bad by StrongAt.good, so the asserted divisibility
by $D^{11}$ follows prime by prime. In $D^2$ each such prime already
has exponent at least two. Only 2 and 3 can need further factors, and
$2^9 3^3=13824$ supplies all the missing powers.

## Application to the raw discriminant

Take $D$ to be the absolute value of the discriminant of an integral
equation obtained by clearing denominators of the supplied rational
model. It is positive by ellipticity. For $p\nmid D$ the local
polynomial from the supplied equation and the upstream Hasse–Weil
definition has quadratic coefficient $p$, as proved by the good-prime
calculation. The full Euler-polynomial agreement in XL.Modularity
then forces $\delta_p=p\ne0$, so $A$ is good there.
No change to a global minimal model is needed.

## Historical context

The numerical restrictions have classical precedents. For primitive
forms with rational coefficients and trivial character the same
three bounds follow from Hiroshi Saito's
[Corollary 3.4 in Nagoya Mathematical Journal 80 (1980), pp. 149–150](https://doi.org/10.1017/S0027763000019097).
Kimball Martin's [Proposition 2.1](https://arxiv.org/pdf/2302.13127)
gives stronger restrictions, including exponent at most 8 at 2 for
rational newforms. The proof above starts with the weaker explicit
StrongAt data and does not need a theorem identifying the supplied
witness as a primitive newform.
