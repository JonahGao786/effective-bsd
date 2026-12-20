# Triangles with a prescribed rational cosine

## The general decision problem

Supply integers $n,s,r$ with $n>0$, $|s|<r$ and $\gcd(r,s)=1$. We use the angle $\theta\in(0,\pi)$ with cosine $s/r$ and area $n\sqrt{D}$, where $D=r^2-s^2$. This convention includes ordinary congruent numbers at $s=0,r=1$. The solver for a general cosine needs none of the special theta series below.

[The paper](../paper/EffectiveBSD.pdf), Theorem 4.4, proves the point correspondence and termination. On the curve

$$
 y^2=x(x-n(r-s))(x+n(r+s))
$$

any rational point with $y\ne0$ supplies adjacent sides $|y/x|$ and $2rn/|y/x|$, with opposite side $(x^2+Dn^2)/|y|$. The verifier checks positivity, the product and the cosine law directly. These imply the strict triangle inequalities. A negative certificate must give rank zero on the squarefree part and pass a separate check that every rational torsion point is killed by two. See [the torsion algorithm](generators.md) and [the signed conductor and derivative test](analytic.md).

For example `python -B -m algorithms.angles 1 1 2` returns the equilateral triangle with sides 2. The point $(3,6)$ doubles to $(1,0)$. The [rank-zero record](../verification/examples/angle-equilateral-rank0.json) certifies the rank of the curve but cannot certify nonexistence of a triangle. The [tests](../tests/test_angles.py) check rejection of such an inference.

## What the rank theorem supplies

[Bo-Hae Im and Minseo Shin, version 2](https://arxiv.org/html/2609.19085v2) state the classical criterion in Theorem 1.1 and their four-angle criteria in Theorems A and 6.3. The BSD input for their converses is the equality of ranks. The announced rank theorem (R) in our paper supplies this for every rational twist appearing there. Theorem B of Im and Shin, on certain primes, already has no BSD premise. Their Lemma 2.2 excludes the extra torsion issue for the four specified cosines. Theorem 6.1 provides the central-value identities. We use these as cited results without claiming a formal verification of the theta correspondence. The general solver avoids the need for any analogous table at another angle.

For $s=\sigma j$, $j=3,4$, $\sigma=\pm1$, and $r=5$, write $n=2^e m k^2$ with squarefree $2^e m$, $m$ odd, $e=0,1$. In Tables 2 and 3 use the block $d=\tau m$ with $\tau=\sigma2^e$ and superscript $\mu=\tau(-1)^{(m-1)/2}$. The residue of $m$ modulo 40 or 120 selects a row if the sign is positive. A missing row means negative sign, hence a central zero and an affirmative answer under (R). With a row, take its coefficient **at $m$**. For example $n=22,s=3$ gives $\tau=2$, $\mu=-2$ and coefficient $16i$ at $11$, hence a negative answer.

## Exact evaluation of the tables

Save the original [arXiv HTML](https://arxiv.org/html/2609.19085v2) as `im.html`. The [reader](../algorithms/im_shin.py) uses only the mathematical cells of Tables 2 through 7 and does not execute HTML. The SHA-256 of the normalized cells is `a43efc8c6bd7c01fa0f50d80a19ee99d3e6aa6c4443e22f3aa4582720fb30d3c`. A change of table content or incompatible markup will stop the reader. No copy of the authors' tables is distributed.

```sh
python -B -m algorithms.im_shin im.html 22 3 --check
python -B scripts/check_angles.py im.html
python -B scripts/angle_witnesses.py im.html
python -B scripts/check_angle_ranks.py
```

The weighted terms in Tables 4 and 5 use ternary forms

$$
 Q=ax^2+by^2+cz^2+rxy+sxz+tyz.
$$

Here the letters are local to the form. Set $A=4ca-s^2$, $B=4cr-2st$, $C=4cb-t^2$ and $\delta=4AC-B^2$. The checks $c,C,\delta>0$ suffice for positive definiteness by the identity

$$
 16cC Q=\delta x^2+(2Cy+Bx)^2+4C(2cz+sx+ty)^2.
$$

To get degree $m$, take $H=|\ell|m$ for the auxiliary discriminant of the row. Loop over integers with $\delta x^2\le16cCH$ and $(2Cy+Bx)^2\le16cCH-\delta x^2$. The remaining quadratic in $z$ gives at most two roots. Test for a perfect square discriminant and exact division, counting a repeated root once. To compute a full prefix, loop instead over the closed interval between the roots, using the integer square root, and retain the positive $Q$ divisible by $|\ell|$. These loops include both signs and all ordered coordinates. With the tables fixed the single-degree search takes $O(m)$ arithmetic and integer square-root operations. The prefix search takes $O(m^{3/2})$ such operations. These bounds concern evaluation after the integer has been reduced to its squarefree part.

The weight of the first kind at an odd auxiliary prime uses a Legendre symbol of the supplied linear form. On its zero line take the symbol of the scalar in the supplied direction, checking all three coordinates. A vector divisible by the prime has weight zero. The factors of the second kind use, in residue order starting at zero, $(0,1,0,-1)$ modulo 4, $(0,1,-1)$ modulo 3 and $(0,1,i,-i,-1)$ modulo 5 when present. Combining them with the signed integral multipliers only requires pairs of integers. Tables 6 and 7 are parsed separately for comparison, never used as the computed coefficient.

## Independent checks

* All 7,200 entries of the 48 series through degree 150 agree with Appendix C. The expansion uses 167 weighted summands and has 265 nonzero entries.
* The [comparison script](../scripts/check_angles.py) evaluates all 488 cases with $m\le150$. The sign from the functional equation agrees in every case, including all 240 negative signs. For 217 positive signs with nonzero coefficient, the central enclosure is strictly positive. It contains zero in the other 31 cases.
* To compare normalizations, put $N$ equal to the conductor of the actual curve and $a$ equal to the selected nonzero coefficient. Equation (17) of Im and Shin and $\Lambda(1)=\sqrt{N}L(1)/(2\pi)$ give

$$
 \frac{\Lambda(1)^2m}{N4^\omega |a|^4}=\frac{\kappa_{\rm row}^2}{4\pi^2}.
$$

Here $\omega$ counts odd primes dividing both $m$ and the level of the base form twisted by $\mu$. They can only be 5, and also 3 when $j=4$. The intervals for the left hand side have a common intersection within each of the 48 rows. Agreement checks a consequence of the formula on this finite sample.

The comparison saves work by using the eight twists $\pm1,\pm2,\pm3,\pm6$ to find the ambiguous local conductor exponents. These cover all square classes over $\mathbb Q_2$ and $\mathbb Q_3$. At 2 the key is valuation parity and odd unit modulo 8. At 3 it is valuation parity and unit modulo 3. Equality of these keys makes the ratio a local square by Hensel lifting. Scaling $x$ by that square and $y$ by the corresponding cube gives isomorphic curves, so their local conductor exponents agree. For primes $p>5$ away from $d$, substituting $x=du$ in the character sum for the trace multiplies the trace of the base curve by $(d/p)$. All other traces are computed directly. The functional equation still has to certify the sign on each curve.

The [witness file](../verification/examples/angle-witnesses.json) gives two points for **every** positive-sign case with a zero coefficient in the sample. The [verifier](../scripts/angle_witnesses.py) adds the full rational two-torsion and tests all nonempty subset sums for rational halves. Sixteen distinct classes give rank at least two. Each new point also gives a triangle. The [last script](../scripts/check_angle_ranks.py) independently recomputes the signed conductor and proves that $\Lambda''(1)\ne0$ in all 31 cases. Thus the rank is exactly two by (R). No vanishing is inferred from an interval containing zero. These last two checks can also be run without the HTML file, omitting `im.html` from the third command. In that mode the verifier checks the supplied examples without checking selection against the article.
