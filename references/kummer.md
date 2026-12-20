# Finite arithmetic certificates for rank

Let $A$ be an abelian variety over a number field $K$. Write $G=A(K)$, $X=\mathrm{Sha}(A/K)$ and $r=\mathrm{rank}\,G$. We assume $G$ finitely generated. The termination argument in the next section needs only the finiteness of one primary component of $X$. The later minimum formulas assume all of $X$ finite.

[Hindry, §1](https://webusers.imj-prg.fr/~marc.hindry/MW-size.pdf#page=1) records the classical finite Kummer sequence and the effective computability of its middle group. These tests are elementary forms of descent. No priority claim is intended.

## Counting the two finite groups

For each positive modulus $n$ let $t_n=\#G[n]$ and $s_n=\#\mathrm{Sel}_n(A/K)$. Then

$$
\#(G/nG)=n^r t_n,\qquad
s_n=n^r t_n\,\#X[n].
$$

Indeed, split $G$ abstractly as a finite group $T$ times a free group of rank $r$. Multiplication by $n$ on $T$ has kernel and cokernel of equal order. The free quotient contributes $n^r$, and the torsion kernel is exactly $G[n]$. The second equality follows by counting the kernel and image of the map from the Selmer group to $X$ in the Kummer sequence. Neither a splitting nor a basis needs to be computed. The formulas make no assumption that the rational torsion embeds into $G/nG$.

## A single fixed prime, with the full primary order as a second output

Fix a prime $p$. Write $S_j=s_{p^j}$, so $S_0=1$. Our Lean test at index $j\geq 0$ compares levels $j$ and $j+1$. This is stage $j+1$ in the manuscript.

Among the enumerated rational points, count $c$ different classes modulo $pG$ by testing differences for divisibility by $p$. A list of $c$ pairwise distinct representatives suffices. The test is

$$
t_p S_{j+1}<p\,c\,S_j.
$$

When it holds, return

$$
u=\log_p(S_{j+1}/S_j),\qquad
q=S_{j+1}/\bigl((p^{j+1})^u t_{p^{j+1}}\bigr).
$$

**Why this works.** Suppose the two Selmer levels are finite. Write $f_j=t_{p^j}$ and $x_j=\#X[p^j]$. Both sequences are nondecreasing powers of $p$. We know $c\leq p^r t_p$. Substituting the exact Kummer sizes into the strict inequality and cancelling positive factors gives

$$
f_{j+1}x_{j+1}<p f_j x_j.
$$

Thus neither factor grew. Equality of successive finite kernel orders implies equality of the kernels, since the smaller is a subgroup of the larger. If $H[p^j]=H[p^{j+1}]$, every $p$-primary element of $H$ belongs to $H[p^j]$. To see this, induct on $a$ such that $p^a y=0$. The successor step applies induction to $p y$ and then uses the equality of kernels. Applying this to $G$ and $X$ proves $u=r$ and $q=\#X[p^\infty]$. Both divisions and the logarithm are exact. This argument requires finiteness at the tested level. A global bound on $\#X$ plays no role.

**Why it terminates.** For a finite primary component, choose an exponent killing each of its finitely many elements and take the maximum. All later kernels equal that component. This applies to $G$ because its torsion is finite and to $X$ by the primary finiteness hypothesis. The fixed quotient $G/pG$ is finite. An exhaustive enumeration of $G$ eventually hits a representative of every class, so $c=p^r t_p$ permanently. At every sufficiently large stage we then have $S_{j+1}=p^r S_j$ and the test succeeds. The argument gives no support bound for the primes dividing $\#X$.

The executable test takes seven integers $(p,j,t_p,t_{p^{j+1}},c,S_j,S_{j+1})$. It rejects a zero upper order and tests the strict inequality before evaluating either output. The computability theorem allows the prime to vary with the input. For the primary order output, the torsion counts are needed at prime powers. For rank alone, our separate specialization at two uses the single count $t_2$.

## Prime levels and the dimension minimum

At a prime modulus $p$ each of the three groups killed by $p$ is canonically a vector space over $\mathbf F_p$. Replacing each cardinality by $p$ to the power of its dimension gives

$$
\dim\mathrm{Sel}_p(A/K)-\dim G[p]=r+\dim X[p].
$$

If $p\nmid\#X$, any nonzero point killed by $p$ would have additive order $p$ dividing $\#X$. Hence the correction vanishes. The minimum over all primes equals $r$, and every prime outside this finite exceptional set attains it. The Lean dimensions use the actual $\mathrm{ZMod}\ p$ module structures on the underlying additive groups. Their equality to the logarithmic counts is proved.

For an effective stopping rule, search for $s_p$ distinct rational classes modulo $pG$. Finding them forces the injection $G/pG\to\mathrm{Sel}_p$ to be onto. A successful list certifies the rank even without global finiteness of $X$. To ensure termination, interleave levels and point prefixes. If $X$ is finite, some fixed prime works and the corresponding finite list must eventually be met.

## A separate one-level test at powers of two

For $n>1$ define $b_n$ as the largest integer $a$ for which $n^a t_n\leq s_n$. Then $r\leq b_n$. For every $n>\#X$ the inequality $\#X[n]<n$ forces $b_n=r$. Thus any unbounded sequence of moduli suffices, including $2,4,8,\ldots$. The proof supplies no effective value of $\#X$. Waiting for repeated values of $b_n$ would give no valid stopping rule.

### A positive stopping test

At a proposed rank $a$, put $m=n^a t_n$. Accept the rank if both conditions hold.

1. $s_n<nm$.
2. A list of $m$ rational points has been found such that no difference of two distinct entries belongs to $nG$.

The first condition implies $r<a+1$. The second implies $m\leq\#(G/nG)=n^r t_n$, so $a\leq r$. This proves soundness. For $a=r$ and $n>\#X$, every choice of one representative per rational class works. The algorithm never has to identify a rational point with an element of a computed Selmer group.

At stage $s$ take $0\leq e,a\leq s$ and set $n=2^{e+1}$. Search lists whose entries are among the first $s+1$ points of a total surjective enumeration, with repetitions permitted in the enumeration. Each test at a fixed stage is finite. Every required list has finitely many indices, so some stage reaches them all. A practical implementation can just retain one point per class as new points arrive, and take $a=b_n$.

A smaller list can be enough. If $M$ distinct classes have been seen, stop as soon as $s_n<nM$ and return $b_n$. Indeed $s_n<nM\leq n^{r+1}t_n$ while $s_n\geq n^r t_n$. Thus the test needs only $\lfloor s_n/n\rfloor+1$ distinct representatives when it succeeds. At a successful level, the list need not exhaust the rational classes. At any $n>\#X$, exhausting them guarantees success.

With a uniform upper bound $B\geq t_n$, a version needing no exact count of rational torsion stops at $B s_n<nM$. Then $n^r\leq s_n<n^{r+1}$ by $M\leq n^r B$, so one returns the integer logarithm of $s_n$ itself. Once $n>B\#X$, all rational classes suffice to trigger the test.

The alternative prime-level rule requiring all Selmer classes to be represented is sound and eventually succeeds. At a power of two, the stricter requirement can fail indefinitely when $X[2]$ is nontrivial. The inequality test avoids that requirement.

## Why powers of two help over number fields

For an elliptic curve in general Weierstrass form, a half of a nonzero point $P$ with first coordinate $u$ must have first coordinate $x$ satisfying

$$
x^4-b_4x^2-2b_6x-b_8-u(4x^3+b_2x^2+2b_4x+b_6)=0 .
$$

This is monic of degree four. For each rational root, solve the Weierstrass equation in $y$, then retain only points that actually double to $P$. This final test handles both signs. A half of the identity is the identity or a point equal to its negative. For a finite point the latter condition is $2y+a_1x+a_3=0$. Substitution into the curve equation gives the cubic $4x^3+b_2x^2+2b_4x+b_6=0$. These steps are finite over a number field with its standard exact representation and polynomial factorization. Iterating this process $e+1$ times and discarding repetitions finds the full fibre of $[2^{e+1}]$. Start from the identity to compute $t_n$, or from a difference to test divisibility. There is no need for general division polynomials in this variant.

The pinned Mathlib has [the duplication formula and denominator test](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Formula.lean#L394-L446) and [the two-torsion criterion](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean#L682-L746). These formulas are useful formalization inputs. They do not supply a certified number-field factorization program.

## Lower bounds without Selmer classes

For any finitely generated abelian group $G$ and any $n>1$, the inequality $a\leq r$ holds exactly when there are $n^a t_n$ points with pairwise differences outside $nG$. This follows from the quotient size formula, independently of Kummer theory. The equivalence applies directly to Mathlib's affine Weierstrass point group when finite generation is supplied.

An executable counter can process a list of point indices without storing any quotient objects. For each index $i$ from zero through $j$, test whether there is $k<i$ with $P_i-P_k\in nG$. Increment the counter if there is no such $k$. Every class contributes once, at its first occurrence. The procedure makes at most $j(j+1)/2$ divisibility tests. A surjective enumeration is allowed to repeat points. It also works when the entire group is finite.

## Finite generation from the upper rank bound

The analytic argument can obtain finite generation directly for the affine group. More generally, suppose $G$ is abelian, its cardinal rank over $\mathbf Z$ is at most the natural number $r$, and $G[n]$ is finite for a fixed $n>0$. Then

$$
\#(G/nG)\leq n^r\#G[n].
$$

To see finiteness as well as the inequality, take any finite list representing different classes. Let $H$ be its integral span. Each pair is still distinct modulo $nH$, since $nH\subseteq nG$. Apply the finitely generated formula to $H$. Both its rank and its $n$-torsion order are bounded by the corresponding quantities for $G$. Thus every finite list has the indicated bound, precluding an infinite quotient.

Apply this with $G=E(K)$ and $n=2$ over a number field. Mathlib proves [torsion finiteness and an approximate parallelogram law](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/Height/EllipticCurve.lean) for the naïve height. It also proves [Northcott finiteness](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/Height/NumberField.lean). The finite quotient just obtained supplies the remaining hypothesis of [height descent](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/GroupTheory/Descent.lean), proving that $E(K)$ is finitely generated. The height is used only to prove finite generation. No step of the search evaluates it.

For elliptic curves over $\mathbf Q$, the pinned upper rank statement already gives such a finite rank bound. The BSD rank statement also gives it directly. This avoids a comparison to the scheme-theoretic point group altogether for this branch.

## Separate analytic argument over the rationals

The [pinned rank statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/Statement.lean#L16-L24) supplies a natural number whose casts are the analytic order at one and the cardinal rank of the affine point group. For this entire $L$-function, the complex analytic order is the first nonzero derivative order. Consequently positive rank is equivalent to $L(1)=0$, and any nonzero derivative of order $a$ gives $r\leq a$. Combine that observation with the lower bound above at $n=2$. A certificate consists of an order $a$, a positive nonvanishing test for $L^{(a)}(1)$, and a point prefix containing at least $2^a t_2$ distinct classes. Pairing the three natural indices gives a fair search. No vanishing test for derivatives of smaller order is required.

One sufficient nonvanishing test uses an integer $v_i$ approximating $(i+1)|z|$ within one, where $z=L^{(a)}(1)$. Accept precisely when $v_i>1$. At zero every allowed integer is at most one. If $z\ne0$, choose $i>2/|z|$. Every allowed integer at this index exceeds one. The estimate is a rational enclosure with absolute error $1/(i+1)$ after division. Lean proves this detection criterion and the resulting reduction of rank computation to certified estimates.

The implementation in the manuscript uses a different test. For a fixed nonzero scale $c$, it encloses derivatives of

$$
\Lambda(s)=c^{-s}\Gamma(s)L(s).
$$

The usual $c$ is $2\pi/\sqrt N$. The completion factor is analytic and nonzero at one, so the two functions have the same first nonzero derivative order. Higher orders can differ. The interval test therefore works directly with $\Lambda$. Its endpoints are signed integers with a common dyadic scale, and the required width at precision $i$ is $2^{-i}$. If the interval contains the derivative and omits zero, the derivative is nonzero. Conversely, an interval of width less than the absolute value of a nonzero real derivative cannot contain both the derivative and zero. The Lean input contract includes reality of the completed derivatives.

The rational specialization implements [point enumeration, division tests and rational two-torsion counts](point-codes.md). It leaves the provider of certified derivative enclosures as a hypothesis. Enclosing a fixed order to arbitrary precision and uniformly enclosing all orders are different requirements. The upper search needs uniformity in the curve, derivative order and precision.

## Interfaces and remaining obligations

The arithmetic statements use the actual definitions of point groups, Selmer groups and Sha in the Family 386 abelian-variety development. The interface inputs are the propositions [SAV.MW and SAV.ShaFinite](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Descent/Interfaces.lean#L14-L25). The full source names the corresponding proofs [SAV.mordellWeil and SAV.afterBaseChange](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Finiteness.lean#L34-L49). The small-interface build leaves these proofs as arguments. For general abelian varieties the point enumeration, divisibility test and computable cardinalities remain inputs. The specialization to rational Weierstrass models is described below.

The cardinal expressions in Lean use Nat.card. An infinite type has Nat.card equal to zero. For this reason the proof establishes positivity and finiteness before treating those expressions as counts. A computability claim requires substantially more than formal equalities among abstract cardinalities.

## Lean entry points

The following declarations are in the namespace `EffectiveBSD.Kummer`.

| File | Selected declarations | Content |
| --- | --- | --- |
| [GroupIndex](../lean/EffectiveBSD/Kummer/GroupIndex.lean) | `index_multiples` | Quotient size for a finitely generated abelian group |
| [Kummer](../lean/EffectiveBSD/Kummer/Kummer.lean) | `card_sel_exact`, `card_sel`, `rank_isLeast` | Exact Kummer orders from the upstream maps and the prime minimum |
| [Dimensions](../lean/EffectiveBSD/Kummer/Dimensions.lean) | `prime_dimension`, `rank_isLeast_dimensions` | The formula in vector-space dimensions |
| [Certificates](../lean/EffectiveBSD/Kummer/Certificates.lean) | `certificate_sound`, `certificate_complete` | Lists of representatives exhausting a finite Selmer level |
| [Primary](../lean/EffectiveBSD/Kummer/Primary.lean) | `primary_eq_of_gap`, `killed_growth` | Stabilization and prime-power growth of kernels |
| [Successive](../lean/EffectiveBSD/Kummer/Successive.lean) | `step_primary`, `step_sound`, `step_seen_complete` | Successive-level stopping criterion, both outputs, and eventual success |
| [PrimeStep](../lean/EffectiveBSD/Kummer/PrimeStep.lean) | `primrec_natLog`, `primrec_primeStep` | Primitive recursion for the executable two-output step |
| [PrimeSearch](../lean/EffectiveBSD/Kummer/PrimeSearch.lean) | `stepInput_sound`, `stepInput_complete`, `computable_rank_primary` | Both outputs for a computable choice of prime |
| [Dyadic](../lean/EffectiveBSD/Kummer/Dyadic.lean) | `rank_iff_threshold`, `rank_iff_coarse_threshold` | One-level rank tests using exact or bounded rational torsion |
| [Bounded](../lean/EffectiveBSD/Kummer/Bounded.lean) | `rank_iff_seen_of_inputs` | A bounded stage formulation for one-level tests |
| [QuotientClasses](../lean/EffectiveBSD/Kummer/QuotientClasses.lean) | `rank_ge_iff_separate`, `initialClasses_exhaust` | Lower-bound witnesses and exhaustion by finite prefixes |
| [ClassAlgorithm](../lean/EffectiveBSD/Kummer/ClassAlgorithm.lean) | `distinctCount`, `computable_initialClasses` | Executable first-occurrence count and its computability from division tests |
| [RankBound](../lean/EffectiveBSD/Kummer/RankBound.lean) | `separate_le_of_rank_le`, `finite_quotient_of_rank_le` | A finite quotient from finite rank and finite torsion at the chosen modulus |
| [AffineGeneration](../lean/EffectiveBSD/Kummer/AffineGeneration.lean) | `affine_fg_of_rank_le`, `affine_fg_of_upper`, `affine_fg_of_bsd` | Height descent directly on the affine model |
| [Connect](../lean/EffectiveBSD/Kummer/Connect.lean) | `models_dyadic`, `computable_rank_of_division`, `computable_affine_rank_of_selmer` | The hypothesis of the main project's numerical search from actual arithmetic groups |
| [Central](../lean/EffectiveBSD/Kummer/Central.lean) | `rank_isLeast_derivative`, `affine_rank_iff_stage` | Analytic rank and finite lower certificates for Weierstrass models |
| [AnalyticSearch](../lean/EffectiveBSD/Kummer/AnalyticSearch.lean) | `computable_affine_rank_of_tests` | Uniform computability from division, torsion and nonvanishing tests |
| [Enclosure](../lean/EffectiveBSD/Kummer/Enclosure.lean) | `detects_iff`, `computable_affine_rank_of_estimates` | Nonvanishing tests from integer approximations with error bounds |
| [DyadicInterval](../lean/EffectiveBSD/Kummer/DyadicInterval.lean) | `excludes_eventually_iff` | Nonvanishing from signed dyadic enclosures |
| [Completed](../lean/EffectiveBSD/Kummer/Completed.lean) | `rank_isLeast_completed_derivative`, `computable_affine_rank_of_windows` | The factor at the center and a reduction using completed derivatives |
| [RationalRank](../lean/EffectiveBSD/Kummer/RationalRank.lean) | `codeRank_of_valid`, `computable_code_rank_of_windows`, `computable_code_rank_of_selmer` | Specialization to all five-coefficient rational models |

The `Connect` theorem for affine curves needs an additive isomorphism between the two point groups. Mathematical existence suffices. The proof transports rank, torsion cardinality and divisibility along a chosen isomorphism, while the actual class tests remain on the given enumeration. It never assumes a computable conversion of point or cohomology codes. The Selmer counts are still inputs for the abelian-variety family. The analytic route avoids this comparison entirely.

In `RationalRank`, the concrete point enumeration, doubling tests and two-torsion counts discharge the corresponding requirements. The input consists of five triples of natural numbers, each encoding a rational coefficient as a difference of the first two entries divided by one plus the third. The rank function is totalized by replacing singular inputs with a fixed elliptic model. Every nonsingular model is left unchanged. In the analytic branch the remaining assumptions are the pinned BSD proposition and a uniformly computable provider of certified derivative enclosures. In the algebraic branch they are the two SAV propositions, existence of suitable point-group comparisons and uniform computability of the Selmer orders. Neither branch has discharged all of its assumptions.

The [reproduction instructions](../lean/README.md) specify the pinned inputs and the bounds of each check.
