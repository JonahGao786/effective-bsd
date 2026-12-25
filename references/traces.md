# Computing ranks from finite good-prime data

We describe what can be recovered from a trace table in place of a curve equation. All assertions about ranks use the upstream rank theorem over $\mathbf Q$ or the upstream finiteness theorem over number fields, as indicated. The trace determination steps themselves are classical. The code implements the first section.

## 1. Elliptic curves over the rationals

Let $S$ contain every prime of bad reduction. Use

$$
R=\prod_{p\in S}p,\qquad
Q=R^2 2^{6[2\in S]}3^{3[3\in S]},\qquad
B=\left\lfloor \frac{Q}{6}\prod_{p\in S}(1+1/p)\right\rfloor.
$$

**Claim.** Suppose the input consists solely of $S$ and the traces $a_p$ at all $p\le B$ outside $S$ for some elliptic curve over $\mathbf Q$ with good reduction outside $S$. These data determine its rational isogeny class. They suffice to compute its rank and a finite certificate of the answer. For any finite extension $L/\mathbf Q$ the same table suffices to compute the rank over $L$ using finiteness of the corresponding Tate–Shafarevich group.

**Proof of determination.** For any realization let $f$ be its weight-two newform of level $N$. Set to zero every Fourier coefficient whose index has a prime factor in $S$. As in [the inversion argument](recovery.md), the resulting series is a finite sum of $f(dz)$ for $d\mid M$, with $NM\mid Q$. Hence it belongs to $S_2(\Gamma_0(Q))$. All coefficients up to $B$ follow by multiplicativity, the usual good prime-power recurrence and the prescribed zeros. By the [Sturm bound](https://wstein.org/papers/generating_hecke/generating_hecke.pdf), the table therefore determines this series. The same bound follows from the weight-two valence formula since vanishing through $B$ would give order strictly above the total zero bound. Any two realizations thus have identical traces outside $S$ and are isogenous over $\mathbf Q$ by Faltings. The rank is invariant under base change of this isogeny to any specified number field, since an isogeny has an inverse up to multiplication by a positive integer.

**Search.** Enumerate integral long equations of the form

$$
a_1,a_3\in\{0,1\},\quad a_2\in\{-1,0,1\},\quad
\max(|a_4|,|a_6|)=h,\qquad h=0,1,\ldots
$$

Require nonzero discriminant supported on $S$ and check each listed trace by counting points. A global minimal integral equation exists over $\mathbf Q$. Its discriminant is supported on the bad primes. With $x=x'+r$, $y=y'+sx'+t$ the first three coefficients become $a_1+2s$, $a_2-sa_1+3r-s^2$, $a_3+ra_1+2t$. Choose $s,r,t$ in that order to obtain the indicated ranges without changing the discriminant. The promised realization guarantees a search hit. No minimization of the model found is required.

**Certificate.** The code returns a matching equation together with a [moment certificate](moments.md) proving its rank under the upstream rank equality. The verifier checks the allowed set, the bound, the list of primes, the trace at every listed prime, the discriminant support and both rank bounds. No search for an equation is needed during verification. A verified certificate proves that the table is realizable and certifies the rank of every realization. The search can run forever on a well-formed but unrealizable table. Section 3 explains a theoretical total alternative for elliptic curves.

For $S=\{11\}$ the bound is $22$. In the order $2,3,5,7,13,17,19$ take the traces $-2,-1,1,-2,4,-2,0$. The program finds $y^2+y=x^3-x^2$. Its zeroth incomplete moment is enclosed in $[597,606]/16384$. For $S=\{37\}$ the bound is $234$ and the second example contains 50 traces. A matched model is $y^2+y=x^3-x$. The point $(0,0)$ supplies the lower bound of one and the first moment lies in $[815,824]/16384$.

```console
python -B -m algorithms.trace_rank --omit 11 --primes
python -B -m algorithms.trace_rank --omit 11 -- -2 -1 1 -2 4 -2 0
python -B -m algorithms.trace_rank --verify verification/examples/trace11.json --omit 11 -- -2 -1 1 -2 4 -2 0
python -B -m algorithms.trace_rank --verify verification/examples/trace37.json
```

In the last command the verifier uses the table inside the file. To bind the verification to an independently supplied table, pass its entries as in the preceding command.

## 2. One finite table for all number-field extensions

**Claim.** From a number field $K$, an integer $g>0$ and a finite set $S$ of finite places, one can compute a finite set $T$ of places disjoint from $S$ with the following property. Given only the Frobenius traces at $T$ of a promised $g$-dimensional abelian variety $A/K$ with good reduction outside $S$, and any finite extension $L/K$, one can compute $\operatorname{rank}A(L)$ under the upstream finiteness theorem. For Galois $L/K$ these inputs also determine and compute the character of the rational representation $A(L)\otimes\mathbf Q$.

**Trace determination.** This is the effective Faltings lemma. See [Alpöge and Lawrence, Lemmas 6.1–6.3](https://arxiv.org/pdf/2408.11653#page=17). For clarity we give the short argument over $\mathbf Z_\ell$. Fix $\ell=2$, put $d=2g$ and enlarge the forbidden set by the places above $\ell$. List all Galois extensions of $K$ of degree at most $\ell^{2d^2}$ unramified outside that enlarged set. This is an effective Hermite–Minkowski computation with the usual local different bound. Include the trivial extension. For every extension and each conjugacy class choose a prime outside the enlarged set representing the class by enumerating primes and computing Frobenius. Chebotarev guarantees termination. Take the union of the chosen primes as $T$.

For two candidate Tate representations let $D$ be the $\mathbf Z_\ell$-span of the pairs of matrices in the simultaneous image, inside $M_d(\mathbf Z_\ell)^2$. This is an algebra, finite free of rank at most $2d^2$. The reduction of the image in $(D/\ell D)^\times$ cuts out a Galois extension on our list by the Néron–Ogg–Shafarevich criterion. This reduction is continuous since the intrinsic lattice topology agrees with the subspace topology. One must reduce inside $D$, which need not be saturated in the ambient matrix algebra.

Taking all conjugates of Frobenius at the selected primes therefore spans $D/\ell D$. By Nakayama the lifts span $D$. The difference of matrix traces vanishes on these lifts, hence everywhere on $D$. Semisimplicity and the isogeny theorem of Faltings give an isogeny over $K$.

**Finding a representative.** Enumerate projective group equations over $K$ with addition and inverse given on finite affine covers, a specified identity and verifications of regularity, smoothness, geometric connectedness, dimension and the group identities. The tests are finite by elimination. Filter by good reduction outside $S$ and the prescribed traces. See [Alpöge and Lawrence, Theorems 7.2 and 7.4 and Remark 7.5](https://arxiv.org/pdf/2408.11653#page=20) for these algorithms. We use their effective arithmetic results, with no appeal to their conditional conclusion about Mordell's conjecture. Alternatively, good reduction can be witnessed by smooth proper group models at the finitely many additional places excluded by spreading out. For the promised input an enumeration finds a representative. The preceding argument shows that any hit works over every extension. Apply the fixed-prime descent algorithm of the paper to the representative over $L$.

**The Galois character.** Suppose $L/K$ is Galois with group $G$. For each cyclic subgroup $C\le G$ compute $r_C$ over $L^C$. If $\chi$ is the required character then averaging gives

$$
|C|r_C=\sum_{s\in C}\chi(s)
=\sum_{D\le C}\varphi(|D|)\chi(s_D),
$$

where $s_D$ is any generator of $D$. The first equality uses $A(L)^C=A(L^C)$ and commutation of invariants with rationalization. The second uses rationality of the character, since generators of a cyclic subgroup have Galois-conjugate eigenvalues and equal traces. Recursion in order of subgroup size gives $\chi$ on every element. No compatibility choices among the models returned by the searches affect this computation.

## 3. Removing the promise for elliptic curves

For elliptic curves over a number field there is a finite effective list up to isomorphism for good reduction outside a prescribed set. See [von Känel, *An effective proof of the hyperelliptic Shafarevich conjecture*](https://arxiv.org/pdf/1310.6727) and [Cremona and Lingham](https://johncremona.github.io/papers/egros.pdf). Check the table against this list. An empty match certifies impossibility. For a determining table, every match gives the same rank over each specified extension. For an arbitrary shorter table one can list the finite set of possible ranks. This last argument uses the effective Shafarevich result in addition to the effective rank theorem. We make no such realization claim for abelian varieties of arbitrary dimension.
