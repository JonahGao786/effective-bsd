# Computing the full rational Mordell–Weil group from the rank

## Result and inputs

Let $E/\mathbf Q$ be given by any nonsingular long Weierstrass equation with rational coefficients. Given the true rank $r$, there is an algorithm computing all rational torsion points, invariant factors and their generators, and rational points whose images form a $\mathbf Z$-basis modulo torsion. It also computes coordinates of arbitrary rational points, decides membership in any specified finitely generated subgroup with witnesses, computes that subgroup's saturation and its index in the saturation, and encloses the regulator to any prescribed positive rational accuracy.

The argument **after the rank is supplied** uses only classical results. In the accompanying code, the entry point taking the rank is called `from_known_rank`. The entry point `generators` obtains the rank from the rank certificate algorithm, or checks an existing rank certificate on the input equation. Both searches use reduced equations internally. Its end-to-end termination and correctness have the same upstream dependency as that certificate algorithm. The routine `torsion_points` needs neither a rank nor the new upstream result.

The primary descent below works with integers, rational numbers and finite multiplication fibers. A separate optional test uses rational bounds on a quadratic form, with no numerical logarithms. Regulator enclosures use explicit errors throughout. No upper bound on the order of a Tate–Shafarevich group is required.

### Background and scope

The method of descending from representatives modulo multiplication is classical. See [Silverman, The Arithmetic of Elliptic Curves, second edition](https://doi.org/10.1007/978-0-387-09494-6), Chapter VIII, for heights and descent, III §1 for changes of equation, III §6 for the degrees of the multiplication maps, and VII §3 for prime-to-residue-characteristic torsion under good reduction. For an index bound from a lower height estimate and the use of reductions to test divisibility, see [Siksek, Infinite descent on elliptic curves](https://doi.org/10.1216/rmjm/1181072159), in particular [Theorem 3.1 and the following section in the author's version](https://samirsiksek.github.io/siksek.github.io/papers/infart2.pdf#page=16). For the duplication quartics, local correction series and discriminant bounds, see [J. Steffen Müller and Michael Stoll, Computing canonical heights on elliptic curves in quasi-linear time](https://arxiv.org/abs/1509.08748), [§§2–4, especially Lemma 4.3](https://www.mathe2.uni-bayreuth.de/stoll/papers/ellheights-arXiv-v2.pdf#page=3). We prove the necessary estimates below, including the ones at 2 and 3. We make no priority claim for these algorithms.

## 1. Coordinates, heights and the reduced model

The formulas below hold for every integral nonsingular equation
$$
 y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6.
$$
Write
$$
 b_2=a_1^2+4a_2,\quad b_4=a_1a_3+2a_4,\quad b_6=a_3^2+4a_6,\qquad
 b_8=(b_2b_6-b_4^2)/4.
$$
Use the projective $x$-coordinate $(X:Z)$ in primitive integers with $Z>0$ at finite points. Put $x(O)=(1:0)$ and $H(P)=\max(|X|,|Z|)$, including $H(O)=1$.

For smaller searches the code uses the global minimal equation from the Euler-data calculation and then performs integral translations to put $a_1,a_3\in\{0,1\}$ and $a_2\in\{-1,0,1\}$. No height estimate depends on minimality. Completing the square and shifting $x$ give short coordinates
$$
 x'=x+(a_2+a_1^2/4)/3,\qquad y'=y+(a_1x+a_3)/2 .
$$
Scaling by $(d^2,d^3)$ for a common denominator $d$ gives an integral short equation. To match the integral short model of the original input to that of the reduced equation, let $e^{12}$ be the discriminant ratio of the first integral short model to the reduced long one. The minimization steps make $e$ a positive integer. If $d_0$ is the scale used to put the reduced long model into integral short form, the map back between the two short forms multiplies their coordinates by $(e/d_0)^2$ and $(e/d_0)^3$. The code checks the twelfth power and the corresponding fourth and sixth powers on the two coefficients. Either sign on the second coordinate gives an isomorphism. All witnesses returned to the caller are converted to the original equation.

The points of $H\le B$ form a computable finite set. Indeed a negative valuation of $x$ forces $2v(y)=3v(x)$ by the integral equation. To see this, for $v(x)<0$ the right side has valuation $3v(x)$. If $v(y)\ge v(x)$, the left side would have valuation at least $2v(x)$, a contradiction. Thus $y^2$ is the unique term of least valuation on that side. At places where $x$ is integral the monic equation in $y$ makes $y$ integral. Hence write $x=n/d^2$, $y=w/d^3$ with $d>0$, $\gcd(n,d)=1$. Loop over $|n|\le B$, $d^2\le B$, and test the integral square
$$
 (2w+a_1nd+a_3d^3)^2
 =4n^3+b_2n^2d^2+2b_4nd^4+b_6d^6 .
$$
The parity needed to recover $w$ follows modulo 4. The two signs give opposite points, so generators need only one sign.

## 2. A lower bound for duplication, including the small primes

Define the integral quartics
$$
 F=X^4-b_4X^2Z^2-2b_6XZ^3-b_8 Z^4,\quad
 G=4X^3Z+b_2X^2Z^2+2b_4XZ^3+b_6Z^4.
$$
The tangent formula gives $x(2P)=(F:G)$. At a finite point $G(x,1)=(2y+a_1x+a_3)^2$. After translating $P$ to the origin, put
$$
 c_2=a_2+3x,\quad c_3=2y+a_1x+a_3,\quad
 c_4=3x^2+2a_2x+a_4-a_1y.
$$
These are the new coefficients of weights 2, 3 and 4, while the coefficient of weight 6 is zero and $a_1$ is unchanged. In this paragraph the $c_i$ are translated coefficients, not the usual Weierstrass invariants. Direct expansion gives
$$
 F(x,1)-xG(x,1)=c_4^2+a_1 c_3c_4-c_2c_3^2.
$$
A common zero of the quartics at a finite $x$ in characteristic zero would therefore be a singular point. At infinity $F=1$. This proves the formula on the exceptional fibers as well.

**Local content.** Fix a prime $p$. If $p\mid Z$, then $F(X,Z)$ is a unit at $p$. Otherwise $x,y$ are $p$-integral and
$$
 v_p(\gcd(F,G))=2s,\qquad s=\min(v_p(c_3),v_p(c_4)).
$$
Indeed if $v_p(c_3)\le v_p(c_4)$, the second quartic has valuation $2s$ and the displayed difference has at least that valuation. Otherwise the $c_4^2$ term alone has valuation $2s$. Interpret a zero coefficient as having infinite valuation. On the translated equation the usual coefficients of weights 4, 6 and 8 become
$$
 b'_4=a_1 c_3+2c_4,\quad b'_6=c_3^2,\quad
 b'_8=c_2c_3^2-a_1c_3c_4-c_4^2.
$$
In the discriminant formula
$$
 \Delta=-(b'_2)^2 b'_8-8(b'_4)^3-27(b'_6)^2+9 b'_2 b'_4 b'_6
$$
every term is divisible by $p^{2s}$. These integral identities do not divide by 2 or 3. For every prime, including 2 and 3, this proves $s\le\lfloor v_p(\Delta)/2\rfloor$. In particular a prime occurring exactly once in the discriminant contributes zero.

**Optional improvement by congruences.** Let $W(x,y)$ denote the right side of the equation minus the left side. Its partials at a point are $c_4,-c_3$. If $s\ge k\ge1$, its reduction $(u,v)$ modulo $p^k$ must satisfy
$$
 W_x(u,v)=W_y(u,v)=0\bmod p^k,\qquad W(u,v)=0\bmod p^{2k}.
$$
The second condition is independent of the choice of lifts of $u,v$ because the first derivatives are divisible by $p^k$. This follows by expanding the polynomial, with integral higher-order terms. Starting at $k=1$, enumerate all surviving lifts through each level. If none survives at level $k$, we have proved $s\le k-1$. Returning to the unconditional discriminant bound at any stage is safe.

At $p=2,3$ the initial search inspects all residue pairs. At $p\ge5$, after the invertible short-model change modulo $p$, a singular cubic $x^3+Ax+B$ is $(x-r)^2(x+2r)$. If $A=0$ then $r=0$, otherwise $r=-3B/(2A)$. There is just one singular point to test. To lift a pair from $p^k$ to $p^{k+1}$ for $k\ge1$, write the extra digits as $h=(h_1,h_2)$. Taylor expansion of the gradient gives the necessary linear equation
$$
 \begin{pmatrix}6u+2a_2&-a_1\\-a_1&-2\end{pmatrix}h
 =-p^{-k}\nabla W(u,v)\pmod p.
$$
When this matrix is invertible only its unique solution needs inspection, at every prime. Otherwise the algorithm tests all digit pairs or reverts to the unconditional bound. The budget only controls this optional refinement. Call the final proved bounds $s_p$ and put $D=\prod p^{2s_p}$.

**Real lower bound.** On $\max(|X|,|Z|)=1$ and $G\ge0$ the maximum of $|F|$ and $G$ has a positive minimum, since the quartics have no common zero. Cover the boundary by $(x,1)$ and $(1,z)$ with each parameter in $[-1,1]$, using the even homogeneous degree. For each interval compute Bernstein coefficients in degree four. Their minimum and maximum bound the polynomial there since the Bernstein basis functions are nonnegative and sum to one. For the initial affine substitution $x=2u-1$ the conversion uses
$$
 u^j=\sum_{i=j}^4 \frac{\binom{i}{j}}{\binom{4}{j}} B^4_i(u).
$$
A factor 12 clears these denominators. Repeated midpoint averaging of adjacent coefficients gives the left and right bisections, with an extra common denominator 16. This is also obtained by substituting $u/2$ and $(1+u)/2$ into the Bernstein basis.

Discard an interval if its upper bound for $G$ is negative. Otherwise a lower bound on the norm is the maximum of zero, the lower bounds on $F$ and $G$, and the negative of the upper bound on $F$. Retain a positive local bound once the coefficient spreads are at most that bound, or prune if it is no smaller than the current global lower bound. Repeated bisection shrinks the spreads uniformly to zero, as is immediate from expressing the restricted polynomial in powers of the rescaled parameter. An infinite descending branch would have a limit point with $G\ge0$ and norm zero. Thus the traversal terminates. The result is a rational $0<\gamma\le1$.

Together these steps prove, with $J=D/\gamma$ and $C$ the larger coefficient 1-norm of $F,G$,
$$
 \boxed{H(P)^4/J\ \le H(2P)\le C H(P)^4.}
$$
The upper bound follows without any reduction estimate. The lower bound applies to every rational point, including infinity and all torsion points.


## 3. Addition and an explicit finite list of generators

For $x(P)=(X:Z)$, $x(R)=(U:V)$ put
$$
 \begin{aligned}
 A_0&=(XV-UZ)^2,\\
 A_1&=2XU(XV+UZ)+b_2 XUZV+b_4 ZV(XV+UZ)+b_6 Z^2V^2,\\
 A_2&=(XU)^2-b_4XUZV-b_6ZV(XV+UZ)-b_8Z^2V^2.
 \end{aligned}
$$
The two projective roots of $A_0T^2-A_1TS+A_2S^2$ are $x(P+R)$ and $x(P-R)$. For a direct check take finite distinct affine $x,u$ and put $g(t)=G(t,1)$. Completing the square gives the two $x$-coordinates
$$
 \frac{(\sqrt{g(x)}\pm\sqrt{g(u)})^2}{4(x-u)^2}
 -\frac{b_2}{4}-x-u .
$$
Their sum and product give the stated coefficients, using $4b_8=b_2b_6-b_4^2$. If $x=u$, the form has one root at infinity and its other coefficients are $G,F$, so it gives $x(2P)$, possibly also infinity. If one input is infinity it is the square of the other linear factor. Thus the form never vanishes identically on a pair of points.

Fix $R$ with primitive $U,V$. For each $i$, bound $|A_i|$ by $M_i H(P)^2$. The constants $M_i$ are computed as exact maxima of absolute binary quadratics on the unit square boundary. For $aX^2+bXZ+cZ^2$ take both endpoints and the vertex, when inside $[-1,1]$, for both dehomogenizations. In particular $M_0=(|U|+V)^2$. Define
$$
 K_R=\max\{M_0,M_2,M_1+\min(M_0,M_2)\},\qquad K_O=1 .
$$
To prove the bound, factor the integral binary quadratic into the primitive linear factors of its two projective roots $(X_\pm:Z_\pm)$ and an integer content. This uses Gauss's lemma. If both heights select numerators, or both denominators, their product is bounded by $|A_2|$ or $|A_0|$. In the mixed case, suppose the dominant term is $|X_+Z_-|$. Then $|X_-Z_+|\le\min(|X_+X_-|,|Z_+Z_-|)$, and the middle coefficient bounds the absolute value of their signed sum. The other mixed case follows on exchanging the roots. Hence
$$
 H(P+R)H(P-R)\le K_R H(P)^2 .
$$

Let $G_0=E(\mathbf Q)$, $T=G_{0,\mathrm{tors}}$. By Mordell–Weil,
$\#G_0/2G_0=2^r\#G_0[2]$.
Two rational points have equal classes precisely when their difference has a rational half. Testing a sum instead is equivalent since signs disappear modulo 2. The finite fibers in the rank algorithm decide this by rational arithmetic. For the torsion classes use the finite quotient $T/2T$, which injects into $G_0/2G_0$ since $2P\in T$ implies $P\in T$.

Take one representative of every torsion class and adjoin points that enlarge the span modulo 2. At each step double the list of representatives by adding the new point or its negative to each old representative. The smaller addition constant may be chosen separately in each pair. An exhaustive point scan by height eventually gives $r$ independent free classes. Verified point witnesses from the rank algorithm can be processed first. The $r$ points $B_i$ are independent modulo torsion, since a primitive relation would give a nontrivial relation modulo 2. The subgroup generated by $T$ and the $B_i$ has finite odd index. The order is finite by equality of ranks and odd because the quotient is 2-divisible. Write $\mathcal R$ for the resulting full representative list, contained in that subgroup.

**Finite generation bound.** Put
$$
 K=\max_{R\in\mathcal R}K_R,\qquad
 B=\left\lfloor(J^2 K)^{1/6}\right\rfloor.
$$
The subgroup generated by $T$, the $B_i$, and all points of $H\le B$ is the whole group. If this failed, choose $P$ of least height outside it. For $R$ in the same class, both $P\pm R$ are doubles. For the sign of lesser height, take $2Q=P\pm R$. Then $Q$ must also be outside the subgroup. The previous bounds give
$$
 H(P)^4\le H(Q)^4\le J H(P\pm R)\le J\sqrt K H(P).
$$
This forces $H(P)\le B$, a contradiction. Integer comparisons compute $B$ exactly. The proof allows division points of either sign and applies in the presence of rational 2- or 4-torsion.

## 4. Torsion and other finite fibers

A torsion point has a finite doubling orbit. At a point of maximum height in that orbit the duplication lower bound gives $H^3\le J$. Conversely, points whose whole forward orbit stays in this finite box are torsion, since a repeated iterate gives an integer annihilator. This alone computes all torsion.

For speed the implementation also uses good reduction. For any prime $p$ of good reduction the prime-to-$p$ part of $T$ injects into the reduced group of order $N_p=p+1-a_p$. One proof is that the kernel of reduction has the formal group parameter at the identity and that multiplication by a $p$-adic unit is invertible there, by its invertible linear term. Equivalently use the finite étale prime-to-$p$ torsion over the smooth proper model. Thus the product of $N_p$ at two distinct good primes is a multiple $M$ of $\#T$. For each further good prime, including a second pass over the first two, keep the current $p$-part and replace the prime-to-$p$ part by its gcd with $N_p$. The multiple remains valid. The six-prime choice affects cost only. The argument includes $p=2$ and uses no injectivity on the $p$-primary part.

Here is an explicit polynomial construction for the odd part $u$ of $M$. Given $x(P)=x$ affine, put $X_1=x,Z_1=1$. For even subscripts set
$$
 (X_{2j},Z_{2j})=(F(X_j,Z_j),G(X_j,Z_j)).
$$
For odd subscripts $2j+1\ge3$ evaluate the $A_i$ of §3 at the two pairs with indices $j,j+1$ and take
$$
 (X_{2j+1},Z_{2j+1})=(A_1-xA_0,A_0).
$$
This removes the known finite root $x(P)$ from the addition form. If $A_0=0$, the other root is infinity and $A_1\ne0$, since the known root is finite and the form is nonzero. Inductively the output is a valid pair for $x([n]P)$ at every finite point. Also $X_n$ is monic of degree $n^2$, and $Z_n$ has degree $n^2-1$ with leading coefficient $n^2$. In the odd step the leading coefficients of $A_0$ and $A_1$ at degrees $n^2-1,n^2$ are $n^2$ and $n^2+1$ respectively. The even step follows immediately from the quartics.

For $u=2j+1>1$ the polynomial
$$
 X_j Z_{j+1}-X_{j+1}Z_j
$$
has degree $(u^2-1)/2$ and leading coefficient $u$. It vanishes precisely at the $x$-coordinates of nonzero $u$-torsion. Indeed the two multiples have equal $x$-coordinate and cannot be equal as points, since $P\ne O$. Multiplication by $u$ has $u^2$ geometric points in each fiber in characteristic zero. The distinct pairs of opposite nonzero $u$-torsion points therefore give exactly the degree in distinct roots. For a finite nontorsion target $S=(X:Z)$ on the $x$-line, use instead $ZX_\ell-XZ_\ell$ of degree $\ell^2$. Each of the $\ell^2$ geometric preimages of the specified point has a different $x$-coordinate since opposite preimages would force $S=-S$ as points. Thus both polynomial types are squarefree.

Their coefficients can be recovered by evaluating at the integers from 0 through the degree. In the falling-factorial basis the $i$-th coefficient is the $i$-th forward difference at zero divided by $i!$, an integer for an integral polynomial. This follows by expressing ordinary powers in the falling-factorial basis by induction. The rank algorithm's exact univariate rational-root test now applies. Recover the possible $y$ values by the rational-square test and verify the multiple. For unusually large odd $u$ the code instead scans the proven torsion box for points killed by $u$. Starting with the resulting odd-order subgroup, take all rational doubling preimages $v_2(M)$ times. These are all of $T$, as follows by applying the power of 2 to a putative torsion point, and every recovered point is torsion.

Finally $T$ has at most two invariant factors because it embeds in geometric $M$-torsion. Search its finite multiplication table for a cyclic generator or an ordered pair of cyclic generators with dividing orders, product of orders $\#T$, and all sums distinct. This also gives an exact torsion-coordinate table.

## 5. Extracting a basis and exact point coordinates

For any list $B_1,\ldots,B_r$ independent modulo $2G_0+T$, the initial subgroup $H_0=\langle B_i,T\rangle$ has odd finite index. In the rational vector space $(G_0/T)\otimes\mathbf Q$ write $P=\sum c_iB_i$. The denominators of all $c_i$ are odd. To recover the $c_i$, keep the representative table with the signed free coefficients of each representative and its torsion component implicit. At each step choose the representative $R$ of the current point $Q$ modulo 2 by a successful division test, and replace $Q$ by a rational half of $Q-R$. Starting with $Q=P$, accumulating the free coefficients of $R$ at weights $1,2,4,\ldots$ gives residues $a_i$ of $c_i$ modulo $L=2^j$ after $j$ steps. This follows by unwinding the equations, since every remaining denominator is odd.

For a residue $a\bmod L$, apply the Euclidean algorithm to $L,a$ keeping pairs $s,v$ with $s\equiv av\bmod L$. Begin with $(L,0),(a,1)$ and $0\le a<L$. Stop at the first $s\le\sqrt L$, allowing zero. Consecutive coefficient signs alternate after the first step, and the determinant of consecutive pairs is $\pm L$. Hence $v\ne0$ and $|v|\le\sqrt L$, because the previous remainder exceeds $\sqrt L$. If $a\equiv b/d$ for fixed integers $b,d$ with $d$ odd, then $ds-bv$ is a multiple of $L$ with absolute value at most $(d+|b|)\sqrt L$ for $d>0$. For large $L$ this is zero, so $s/v=b/d$.

Combine the guessed coordinates over their least common positive denominator $m$, giving a vector $n_i/m$. The early filters in the code ask that $m$ be odd and $m,|n_i|\le\sqrt L$, which are eventually satisfied. A result is accepted **only** after checking the exact group identity
$$
 mP-\sum n_iB_i\in T .
$$
Independence gives uniqueness, and the reconstruction argument proves termination. Once a full basis is known, centered integer residues with $m=1$ suffice. The remainder in the identity is then precisely the torsion coordinate of the given point.

For a point in the finite list of §3, if $m=1$ the current subgroup already contains it. Otherwise its image modulo the current subgroup has order $m$, and the relation with coefficients $(-m,n_1,\ldots,n_r)$ is primitive. To exchange generators, fold each pair of coefficients $a,b$ and points $A,B$ into the pair
$$
 (a/g)A+(b/g)B,\qquad -tA+sB,\qquad
 g=\gcd(a,b)=sa+tb.
$$
The change has determinant one, and $aA+bB$ becomes $g$ times the first new point. The final accumulated point lies in $T$, so discard it and keep the other $r$ points. Together with $T$ these generate the enlarged subgroup and are independent modulo torsion. Its index in $G_0$ is still odd, preserving the hypothesis for all subsequent steps. The product of the enlargement factors is the exact index of the original subgroup in the final group. The bound of §3 continues to apply using the original representatives since the subgroup only grows.

## 6. Membership and saturation

The resulting coordinates identify $G_0$ with $\mathbf Z^r\oplus\bigoplus_i\mathbf Z/d_i\mathbf Z$. Given generators of a subgroup $H$, make their coordinate columns and append columns $d_i e_{r+i}$ for the torsion relations. Integer column elimination with Bézout operations now decides whether a target belongs to their span. In successive rows combine the entries to a single gcd pivot, subtract the necessary multiple from the target when divisible, and retain the other columns, zero in all previous rows. Failure of divisibility or a nonzero target in a zero row proves nonmembership. Carrying an identity matrix along records the coefficients of a positive witness. For a homogeneous system the surviving columns from the identity block form a basis of the integral kernel, by unimodularity of all operations on the remaining variables.

The saturation $\{P:\exists n\ge1,\ nP\in H\}$ contains $T$. On the free quotient its lattice is the set of integral vectors in the rational span of the input columns. Compute a basis by taking the integral orthogonal kernel twice. This works because the integral kernel spans the rational kernel after clearing denominators. Lift the basis using the ambient free generators and append the torsion generators. In these new coordinates the input columns and torsion relations have full row rank. The product of the absolute gcd pivots is the index of their span in the ambient lattice, hence the index of $H$ in its saturation. The same method applies to the empty subgroup and in rank zero.


## 7. Optional index bound for large height searches

The finite scan in §3 is sufficient for termination. A large discriminant or a large initial representative may make it impractical. We give a second certificate which can replace that scan if it excludes all remaining prime divisors of the index.

For this section only, use base-2 logarithms. Write $h(P)=\log_2 H(P)$ and
$$
 q(P)=\lim_{j\to\infty}4^{-j}h(2^jP).
$$
The bound of §2 shows convergence by telescoping and gives
$$
 h(P)-\tfrac13\log_2 J\le q(P)\le h(P)+\tfrac13\log_2 C .
$$
By homogeneity of the addition forms of §3 there is a uniform constant $A$ with $K_R\le A H(R)^2$. Applying that inequality to the $2^j$-multiples and passing to the limit gives
$q(P+R)+q(P-R)\le2q(P)+2q(R)$.
Applying it to $P+R,P-R$ gives the reverse inequality because $q(2P)=4q(P)$. Thus the parallelogram law holds. The resulting polarization is symmetric bilinear. Indeed for fixed $R$ the difference $d(P)=q(P+R)-q(P-R)$ is odd and satisfies $d(P+Q)+d(P-Q)=2d(P)$. Exchanging $P,Q$ gives additivity. In particular $q(nP)=n^2q(P)$, and torsion is in the radical.

### A uniform positive lower bound by good reductions

For each good prime $p$, let $b_p$ be the order of the reduced group. If $p\ne2$ and $E(\mathbf Q)[2]$ has four elements, one may replace $b_p$ by half the order, since the 2-primary part of the reduced group is then noncyclic. These choices both annihilate the reduced group. For any positive integer $n$, take a finite list of such $p$ with $b_p\mid n$, and let $W$ be their product. For every nontorsion $P$, the finite point $nP$ reduces to $O$ at every listed prime. Therefore its primitive $x$-denominator is a multiple of $W^2$, since finite $p$-integral $x$ would give finite reduction and every denominator is a square. This proves the rational lower bound
$$
 q(P)\ge\frac{\log_2(W^6/J)}{3n^2}\ \ge\
 L_n=\frac{\lfloor\log_2(W^6/J)\rfloor}{3n^2}.
$$
A positive bound must exist if enough primes and multipliers are tried. A single sufficiently large good prime and the order of its reduction suffice. The optional optimization inspects good primes up to 257 and multipliers $1,\dots,256$, keeping the best positive $L=L_n$ or reverting to §3. The floor of the binary logarithm of a positive rational uses the difference of integer bit lengths and one comparison. For each initial generator take
$$
 U_i=\left\lceil\log_2(C H(4B_i)^3)\right\rceil/48 \ \ge\ q(B_i).
$$

### Lattice estimate

On the real vector space of $G_0/T$ the form $q$ is positive semidefinite by density of rational directions. Use an arbitrary abstract integral basis for this argument. Add $\varepsilon$ times its standard Euclidean quadratic form to make it positive definite. Nonzero integral vectors have squared length at least $L$ in every such metric. The open balls of radius $\sqrt L/2$ around lattice points are disjoint. Integrating their characteristic functions over a fundamental region bounds the covolume below by $V_r(\sqrt L/2)^r$, where $V_r$ is unit ball volume. This bound survives as $\varepsilon\downarrow0$ by continuity of the Gram determinant, proving also that the unperturbed form is positive definite. The same conclusion always holds, since a positive $L$ exists even if the short optimization search did not find one.

The covolume of the subgroup generated by the $B_i$ in this metric is at most $\sqrt{\prod_i U_i}$ by Hadamard's inequality. Since the subgroup contains $T$, its index $I$ in $G_0$ satisfies
$$
 I^2\le\frac{4^r\prod_i U_i}{V_r^2 L^r}.
$$
Use $V_0=1,V_1=2,V_j=(2\pi/j)V_{j-2}$, replacing $\pi$ by 3 to get a rational lower bound. The recurrence follows by slicing in two coordinates and integrating in polar coordinates. Taking an integer square root now gives a certified index limit.

### Odd-prime tests

The index is already odd. Let $\ell$ be an odd prime at most the index limit. If $\ell\mid I$, some $Q$ outside the subgroup has $\ell Q$ inside. Write $\ell Q=\sum n_iB_i+T_0$ with $T_0\in T$. The $n_i$ cannot all vanish modulo $\ell$, since then subtracting a combination of the $B_i$ from $Q$ would give a torsion point. Multiplying the relation by an integer prime to $\ell$ and adding multiples of $\ell$ times subgroup elements shows that it suffices to test
$$
 S=\sum n_i B_i+T_0
$$
for a single lift of each projective direction $(n_i)$ modulo $\ell$ and all $T_0\in T/\ell T$. Every such $S$ is nontorsion. In rank two one may use small lifts $(v,s)$ of $(1,a)$ from the Euclidean reconstruction in §5 with modulus $\ell$. The denominator $v$ is nonzero modulo $\ell$ since $0<|v|\le\sqrt\ell$. Canceling a common factor preserves the direction. Include $(0,1)$ separately.

At a good prime $p$ with $\ell\mid N_p=\#E(\mathbf F_p)$, the existence of $\ell Q=S$ forces $[N_p/\ell]S$ to reduce to infinity. If $x(S)$ is $p$-integral and the integral multiplication denominator polynomial $Z_{N_p/\ell}(x(S))$ of §4 is a unit modulo $p$, then this multiple has finite reduction and the candidate is excluded. A zero test modulo $p$ is inconclusive and never accepted as proof of divisibility. The remaining small-prime fibers can be solved exactly by §4. A rational preimage gives an enlargement of index factor $\ell$ by the unimodular exchange in §5. Repeating this process can only enlarge the subgroup finitely many times because its original index was finite.

If every candidate of every possible prime is excluded, the subgroup already equals $G_0$. The implementation bounds the cost of this optional test. A failed or incomplete exclusion always leads to the finite scan of §3. No local-to-global divisibility conjecture is used. Starting with an incorrect rank, or only an unverified numerical upper estimate for the rank, would invalidate the argument.

## 8. Certified canonical heights and regulators

Now use natural logarithms and the full $x$-height convention of [Müller–Stoll, §3](https://www.mathe2.uni-bayreuth.de/stoll/papers/ellheights-arXiv-v2.pdf#page=3). Thus
$$
 \widehat h(P)=\lim 4^{-j}\log H(2^jP),\qquad
 \langle P,Q\rangle=\tfrac12(\widehat h(P+Q)-\widehat h(P)-\widehat h(Q)).
$$
This convention is twice the height defined with an extra factor $1/2$ before the limit. A rational affine change of the $x$-coordinate changes $\log H$ by a bounded amount by applying an integral matrix and its inverse on primitive projective coordinates, so the limit is independent of the chosen rational equation.

Let $P_i=2^iP$, $u_i=(X_i/H_i,Z_i/H_i)$ for the primitive coordinates of $P_i$, and
$a_i=\max(|F(u_i)|,G(u_i))$.
The normalized pair $u_{i+1}$ is obtained by dividing $(F(u_i),G(u_i))$ by $a_i$, up to a possible simultaneous sign at infinity that does not change the next quartics. Let $e_{p,i}$ be the $p$-valuation of the common content of $F(X_i,Z_i),G(X_i,Z_i)$. Telescoping the exact height identity gives
$$
 \widehat h(P)=\log H(P)
 +\sum_{i\ge0}\frac{\log a_i-\sum_{p\mid\Delta}e_{p,i}\log p}{4^{i+1}} .
$$
Every summand numerator is between $-\log J$ and $\log C$. Therefore after $k$ steps the absolute tail is at most $\log(\max(J,C))/(3\cdot4^k)$. A sufficient upper bound on the numerator is the larger of the bit length of $C$ and $1+\lfloor\log_2 J\rfloor$, computed by integers.

**Finite local arithmetic.** For any $p$ with $s_p>0$, start from the primitive coordinates modulo $p^{2s_pk+1}$. At each step evaluate both quartics in this residue ring, strip the common power $p^{e_{p,i}}$, and decrease the working exponent by $e_{p,i}$. Section 2 proves $e_{p,i}\le2s_p$, so the exponent remaining before each step is strictly greater than the possible content. The reduced pair is the next primitive pair up to scaling by a $p$-adic unit. Homogeneity preserves the next content under such scaling. This proves every integer in the finite sum exactly, without constructing the enormous rational multiples.

**Real arithmetic.** Evaluate the normalized recurrence by outward dyadic interval arithmetic. Each $a_i>0$. If a working norm interval meets zero, increase precision and start the finite computation again. An interval entirely on one dominant coordinate permits setting that normalized coordinate exactly to $1$ or $-1$ according to its sign. For any positive rational endpoint, scale by a power of two to $y\in[1,2)$ and use
$$
 \log y=2\sum_{j\ge0}\frac{t^{2j+1}}{2j+1},\qquad
 t=(y-1)/(y+1)\in[0,1/3].
$$
The tail after $n$ terms is at most $(3/4)9^{-n}$. At $b$ working bits use $n=\lceil b/3\rceil$ and widen by one working unit. Add the exponent times the interval for $\log2$. Monotonicity bounds logarithms of positive intervals. For a fixed truncation level every finite operation converges with increasing working precision, including the logarithm series whose geometric contraction makes the accumulated rounding errors tend to zero. The code separately bounds the rounding width before widening by the analytic tail. Consequently arbitrary absolute accuracy is attained.

Apply polarization entrywise and compute the determinant of the free Gram matrix by interval Schur complements. The positive definiteness proved in §7 guarantees all exact pivots are positive. Retry when a pivot is not separated from zero or when the final width is too large. Increasing the height accuracy as well as working precision gives convergence by continuity. The rank-zero determinant is one. Both public routines return closed dyadic intervals of width at most $2^{-h}$ for any nonnegative integer $h$. These are computable real values with an explicit error guarantee, without an assumption that the regulator has a closed algebraic expression.


## 9. Implementation and certificates

The modules form a standard-library Python implementation alongside the rational rank code. From the checkout root, a complete example is

~~~text
python -B -m algorithms.group --regulator-bits 48 --output group389.json 0 1 1 -2 0
python -B -m algorithms.group --verify group389.json 0 1 1 -2 0
~~~

A proposed input curve on the verification command line binds the file to that curve. Without coefficients the verifier takes the curve from the embedded rank proof. To reuse an existing rank certificate pass `--rank-proof` with its path when producing a group certificate. New output paths are opened exclusively. As with rank certificates, exact recomputation can be expensive on arbitrary files, so use suitable resource limits on untrusted input.

~~~python
from fractions import Fraction
from algorithms.fibers import Curve
from algorithms.mordell_weil import generators, torsion_points, from_known_rank
from algorithms.regulator import canonical_height, regulator

E = Curve(0, 1, 1, -2, 0)
G = generators(E)
assert G.rank == 2
P = G.point((6, 12))
assert G.coordinates(P) == (6, 12)
assert G.relation(P, [G.point((2, 4))]) == (3,)
assert not G.contains(G.point((0, 1)), [P])
L = G.saturate([P])
assert L.index == 6
lo, hi = regulator(G, h=48).endpoints()
assert hi - lo <= Fraction(1, 1 << 48)
~~~

Public point arguments use the original Weierstrass equation. `None` is the identity. Coordinate vectors contain the free coordinates followed by the torsion coordinates in invariant factor order. The regulator routine takes a full group as input. Its termination presumes the certified free basis or a correct known-rank input.

A group certificate includes a rank certificate, the proposed free points and generators for the torsion with their orders. The verifier checks the rank, recomputes the entire torsion subgroup and verifies that the free list is independent modulo torsion and doubling. In rank zero this finishes the group calculation. There are two positive-rank verification paths.

* In a **height certificate** the record gives representative vectors in the proposed generators. Their parity patterns on the free coordinates and on the even torsion factors must each occur exactly once. Since the proposed generators map onto the full quotient by doubling, this proves coverage. Recompute $B$ and enumerate the bounded points of §3 in deterministic order, retaining one point from each opposite pair. For each require an integer coordinate vector in the proposed generators and check its exact sum. This proves generation by the finite descent. Verification has no search for coordinates and no open-ended point enumeration.
* In an **index certificate** the verifier recomputes the lower and upper estimates, the resulting integer index bound, and every prime and direction test of §7. The small summary in the record is checked against this recomputation. Any unresolved prime or a successful enlargement rejects the certificate. A bound by itself is insufficient.

If requested, the record also includes a regulator enclosure, recomputed only after basis validation. The input accuracy $h$ is an absolute width target $2^{-h}$. A record with endpoint integers `low`, `high` and exponent `bits` represents the closed interval obtained by dividing both integers by $2^{\text{bits}}$.

### Examples and comparisons

The following table gives selected end-to-end examples. The listed height limit depends on the chosen representatives. Different valid bases or point orders can change it.

| Cremona model | Rank | Torsion factors | Generation proof |
|---|---:|---|---|
| 11a1 | 0 | 5 | Entire torsion subgroup |
| 37a1 | 1 | trivial | $H\le1$ |
| 154a2 | 1 | 2 | Index at most 7, primes 3, 5 and 7 excluded |
| 389a1 | 2 | trivial | $H\le2$ |
| 5077a1 | 3 | trivial | $H\le3$ |
| 234446a1 | 4 | trivial | $H\le31$ |
| Conductor 19047851 | 5 | trivial | $H\le33$ |

For the [rank-five group](../verification/examples/group-19047851.json), the original equation has coefficients $(0,0,1,-79,342)$. With the 32 subset sums as class representatives one may take $J=4096/889$ and $K=69\,868\,738$. There are 24 affine points up to sign in the resulting box. The record gives the coordinates of every such point and an interval of width at most $2^{-96}$ for the regulator. The midpoint is approximately 14.79052757013112848.

For 37a1, starting the known-rank algorithm with no supplied points first finds a free class generating a subgroup of index 3. The finite search enlarges it to the full group. For 389a1, starting from three times $(0,0)$ and five times $(1,0)$ gives an index-15 subgroup, and the returned enlargement factor is 15. The standalone unit tests also exercise rational rescalings, torsion of order 4, mixed free and torsion subgroups, rank-deficient saturation, nontrivial local content at 2 and 3, malformed records and a false full-basis claim of index 3.

For independent data use J. E. Cremona's [elliptic curve tables](https://johncremona.github.io/ecdata/), specifically [Table 2](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allgens/allgens.00000-09999) and [Table 4](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allbsd/allbsd.00000-09999) for conductors below 10,000. Place the two unmodified files in one folder. The script `scripts/check_generators.py` takes that folder as its argument and checks their digests. This comparison uses **tabulated ranks** and measures the post-rank algorithm separately.

The comparison checked the torsion factors on 64,687 models and the duplication bound on all 77,815 listed generators, then full generator lattices and regulators on all 2,214 models of conductor at most 500 plus 4602a1, 5077a1 and 5478j2. In this second set 2,168 calls used no initial free witnesses, while 49 used the tabulated free points to initialize the search. Eighty-three calls enlarged a proper starting subgroup. The 689 positive-rank outputs used the finite height argument in 418 cases and the optional index argument in 271. Every listed generator had integral coordinates in the returned basis and the listed span had index one. In particular, the good-prime bounds for 4602a1 and 5478j2 reduced the tests to index limits 113 and 144.

All 2,217 regulator intervals, computed to width at most $2^{-60}$, were within one unit of the last decimal place printed in the table. Eight differed by over half a last-place unit, with maximum midpoint discrepancy below 0.519 units. These comparisons test agreement at the precision of the reference data. The table's printed decimals are not assumed to be correctly rounded.

The eight cases were checked separately by first using an exact small multiple with nonsingular reduction at all finite primes, then evaluating the real doubling orbit from tangent slopes with 180-digit decimal arithmetic over 70 doublings. For a point $Q$ with such reduction, put $x_i=x(2^iQ)$, $y_i=y(2^iQ)$. Finite correction terms vanish, so telescoping gives
$$
 \widehat h(Q)=\log \operatorname{den}(x_0)
 + \sum_{i=0}^{k-1} 2\cdot4^{-i-1}\log|2y_i+a_1x_i+a_3|
 +4^{-k}\log\max(1,|x_k|)+O(4^{-k}).
$$
Divide by the square of the initial multiplier. This separate numerical calculation fell inside the $2^{-100}$-width intervals in all eight cases, 58a1, 99a2, 117a2, 156a1, 262b1, 333a2, 405d1 and 434a1. The [tangent calculation](../scripts/check_regulators.py) repeats these eight checks and the rank-five example at 180 and 260 decimal digits with 70 and 86 doublings respectively. For both runs all nine estimates lie in the corresponding certified intervals of width at most $2^{-100}$. Supply the same table directory as above, or omit it to check only the rank-five example. The rigorous error guarantee comes from §8.

No complexity bound is asserted. Large generator heights, large index limits, discriminant factorization and coefficient growth can make a finite calculation very slow. The fallback in §3 may have a much larger search region than the examples. Neither the data comparisons nor the finite certificates constitute a Lean proof.
