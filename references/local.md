# Local arithmetic implementation and proof

[EulerData](../algorithms/euler.py) takes a rational Weierstrass curve.
```
from algorithms.euler import EulerData
from algorithms.fibers import Curve

E = Curve(0, 1, 1, -2, 0)
p, M = 7, 1000
data = EulerData(E)
data.model, data.discriminant, data.bad_primes
data.ap(p), data.local_factor(p)
data.conductors, data.candidates
a = data.coefficients(M)    # [0, 1, a2, ..., aM]
```
Computed traces and coefficients are retained for larger M. Signed candidates are pairs (N,w). Their count is at most 56.

## Minimization

For an integral long model with nonzero discriminant, factor its absolute discriminant by trial division. For each prime dividing it, while the current valuation is at least twelve, test substitutions x=p²X+r and y=p³Y+p²sX+t. The transformed coefficient numerators before division by p^i, for i=1,2,3,4,6, respectively, are

    a1 + 2s
    a2 − s a1 + 3r − s²
    a3 + r a1 + 2t
    a4 − s a3 + 2r a2 − (t+rs)a1 + 3r² − 2st
    a6 + r a4 + r² a2 + r³ − t a3 − rt a1 − t².

The transformed discriminant is Δ/p^12. Existence of a p-integral translation to coefficients divisible by p^i whenever the model is nonminimal is [Cremona and Sadek, Local and global densities for Weierstrass models of elliptic curves, Prop. 2.1(2)](https://arxiv.org/pdf/2003.08454#page=6). See also Silverman, The Arithmetic of Elliptic Curves, 2nd ed., III §1, Table 3.1.

One can verify existence directly from the change-of-model formulas. Any smaller integral model has scaling u with v_p(u)≥1, hence all five displayed expressions are integral and divisible by p^i. The first three imply that r,s,t are integral at p≥5. At p=3 they imply s integral and v(r),v(t)≥−1. If v(r)=−1, then r³ alone has smallest valuation in the final expression, impossible. Hence r and then t are integral. At p=2, v(s)≥−1. If v(s)=−1, then v(r)=−2 from the second and v(t)≥−3 from the third. Now 3r² alone has smallest valuation in the fourth, impossible. Thus s and r are integral. If t were nonintegral the term −t² alone would have smallest valuation in the final expression. This proves integrality. Since v_p(u)≥1, replacing u by p still works.

Integral translations in (X,Y) let us take 0≤s<p, 0≤r<p², 0≤t<p³. Explicitly X=X'+R and Y=Y'+SX'+T replace (s,r,t) by (s+pS,r+p²R,t+p²sR+p³T). Reduce the last coordinate only after reducing r, which accounts for the cross term. Solve the first three congruences successively, with at most gcd(2,p) gcd(3,p²) gcd(2,p³)≤4 triples to check. Each success lowers the valuation by 12 and preserves minimality at other primes, since the change is an integral isomorphism there. Thus local failure or a valuation below 12 proves minimality, and the finite process gives a global minimal equation.

## Point counts and conductor

Let a_p be p+1 minus the total number of points on the reduced projective cubic, counting the point at infinity and all singular points. At 2 enumerate the four affine pairs. For odd p count roots of (2y+a1 x+a3)²=4x³+b2 x²+2b4 x+b6 using the table of counts of square roots modulo p.

At a bad prime p≥5 the same count has the shortcut a_p=χ(−c6) for the quadratic character extended by zero. Indeed translation to a short model preserves c6. The singular polynomial is (x−r)²(x+2r) and −c6=(12r)³. The character sum for the affine count, beyond the base p, equals ∑_{x≠r}χ(x+2r)=−χ(3r). This includes the triple-root case. At every bad prime, a_p=+1, −1 or 0 according as the singularity is a split node, nonsplit node or cusp. The smooth locus has p−1, p+1 or p points, respectively, and the singular point contributes one more. This is the standard local coefficient formula for a minimal equation.

At a multiplicative prime the conductor exponent is 1. At an additive prime it lies between 2 and min(v_p(Δ_min), 2+6v_p(2)+3v_p(3)). The first bound follows from Ogg–Saito, the second from Lockhart–Rosen–Silverman and Brumer–Kramer. See [Silverman, The Arithmetic of Elliptic Curves](https://doi.org/10.1007/978-0-387-09494-6), Appendix C §16 and Prop. C.16.2, and [Silverman, Advanced Topics in the Arithmetic of Elliptic Curves](https://doi.org/10.1007/978-1-4612-0851-8), IV, Theorem 10.4. The bounds over Q are also listed on [A. V. Sutherland, MIT 18.783 Spring 2021, lecture 24, slide 18](https://ocw.mit.edu/courses/18-783-elliptic-curves-spring-2021/17d693389d2ad0a5e0627da111a08428_MIT18_783S21_Slides24.pdf#page=18). Only the exponents at 2 and 3 can be ambiguous, giving at most 7·4=28 levels times two signs.

For n>1 and any prime p|n compute a_n=a_p a_{n/p}−p a_{n/p²} with the last term omitted if p² does not divide n or p is bad. This follows by multiplying the power series by the local inverse Euler polynomial. A sieve supplies prime divisors. No assignment of exponents at 2 and 3 affects these coefficients.

## Tests

The tests compare entire tables a_0 through a_1000 against the digests of LMFDB q-expansions for the labels 11.a3, 32.a3, 36.a1, 37.a1, 256.a1, 389.a1. Source addresses have the form https://www.lmfdb.org/EllipticCurve/Q/download_qexp/389.a1/1000. All six fetched vectors agreed entry by entry. Other tests count all affine pairs directly for both smooth and singular cubics over 11 small fields, check minimal discriminants after rational rescalings, check conductor inclusion and sample local factors, and verify the incremental table computation.

## Reproducing the larger comparison

J. E. Cremona's [Table 2 and Table 3](https://johncremona.github.io/ecdata/) give independent checks of minimal models, conductors, generators and local traces. The files used here are [allgens.00000-09999](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allgens/allgens.00000-09999) and [aplist.00000-09999](https://raw.githubusercontent.com/JohnCremona/ecdata/master/aplist/aplist.00000-09999). Save their unmodified bytes in one directory, then run `python -B -m scripts.check_cremona path/to/directory`. The check script contains the expected SHA-256 digests. No driver depends on these tables.

All 64,687 models of conductors below 10,000 passed in the comparison on 20 December 2026. On each row we converted the supplied minimal equation to an integral short equation and recovered the supplied discriminant via global minimization. The conductor candidates included the tabulated conductor in every case. All 1,632,716 local traces matched, testing every prime below 100 and each remaining prime of bad reduction. At the bad primes Table 3 gives Atkin–Lehner eigenvalues, so we used a_p = −w_p for p exactly dividing N, and zero when p² divides N. Multiplicities here count a comparison for each model, even within one isogeny class. The 64,687 models belong to 38,042 isogeny classes.

The 2-torsion count agreed with the listed torsion factors on every row. Each of the 36,650 free generators had no rational half. Of the 41,165 listed torsion generators, those of even order had no rational half and those of odd order had precisely #E(Q)[2] rational halves. Doubling each of the 77,815 generators and recovering all rational halves returned the original generator and exactly #E(Q)[2] points. These are regression checks against an external database. They do not establish independent new rank or conductor certifications.

The same script isolates the signed level by the functional equation for the first curve in each of the 971 isogeny classes of conductor at most 500. It compares the level with the table and the sign with the parity of the tabulated rank. In this run all 971 matched after 1,012 trials in total. The rank comparison is a diagnostic, with no use of a table in computing the sign.
