# Rigorous evaluation by Gaussian lattice sums

This note explains the optional Python implementation in [lattice.py](../algorithms/lattice.py). Its input is a positive squarefree integer $d$ and a precision $h\ge 0$. It produces a closed dyadic interval of width at most $2^{-h}$ containing $L(E_d,1)$, where $E_d$ has equation $y^2=x^3-d^2x$. No conductor computation, root-number formula or Tunnell coefficient enters the calculation. Nonvanishing is certified when the interval excludes zero. A single interval containing zero is inconclusive. The [Lean proofs of central vanishing](central-zero.md) identify the character and Euler product. This note proves the approximation bounds for the Python implementation separately.

## Exact identity

Write $e=d$ for odd $d$ and $e=d/2$ for even $d$. Put $M=4e$, identify $p=(a,t)\in\mathbf Z^2$ with $a+it$, and let $s=(j+ik)/M$ for $0\le j,k<M$. Define
$$
 R(z)=\begin{cases}z|z|^{-2}e^{-\pi |z|^2}&z\ne0,\\0&z=0.\end{cases}
$$
For $u=j+ik$, put $W(j,k)=\left(\frac{N(u)}e\right)U(j,k)$, where $U=0$ for even norm. At odd norm $U$ is the unit making $Uu$ primary. For even $d$ multiply this unit by $-1$ at norms $5\bmod8$. Both choices are periodic modulo $4$, and $W$ has period $M$.

To track the normalization put $\Theta_s(v)=\sum_p(p+s)\exp(-\pi v|p+s|^2)$. At complex arguments $w$ with $\Re w>3/2$, the series of the [Gaussian character](central-zero.md) satisfies
$$
 \pi^{-w}\Gamma(w)L(E_d,w)
 =\frac{M^{1-2w}}4\sum_{j,k} W(j,k)
   \int_0^\infty v^{w-1}\Theta_s(v)\,dv .
$$
The substitution is $z=M(p+s)$. The Gaussian Fourier transform with negative exponent has transform $v^{-1}\exp(-\pi |p|^2/v)$ in two dimensions. Differentiating in the two frequency coordinates gives the transform of the linear factor. Thus Poisson summation yields
$$
 \Theta_s(v)=-i v^{-2}\sum_{p=(a,t)}
 e^{2\pi i(ja+kt)/M}p\, e^{-\pi |p|^2/v}.
$$
Split the integral at 1 and substitute $v=1/u$ on the lower half. Both resulting integrals decay exponentially since the zero mode in each sum has zero numerator. On any compact set of $w$, a fixed power of $v$ or $u$ times the Gaussian majorizes all terms, giving analytic continuation and allowing termwise integration. At $w=1$, both powers are zero and the integral of $\exp(-\pi v |z|^2)$ from 1 to infinity is $\exp(-\pi|z|^2)/(\pi|z|^2)$ for $z\ne 0$. This gives
$$
 L(E_d,1)=\frac{1}{4M}\sum_{j,k=0}^{M-1}W(j,k)
 \sum_{p\in\mathbf Z^2}
 \left(R(p+s)-i\,e^{2\pi i(ja+kt)/M}\,R(p)\right).
$$
The factor $M^{-1}$ is essential. At the center the change of scale contributes $M^2$ on the norm and $M$ in the linear numerator. The character includes the factor $1/4$ to count a Gaussian ideal once. The factor $\pi$ from passing to the uncompleted central value cancels the $1/\pi$ in the integral of the Gaussian exponential.

Taking real parts suffices. Indeed, $W(j,-k)=\overline{W(j,k)}$. Conjugation of the first sum permutes its terms by reflecting the second integer coordinate, adjusting by one if the representative of $-k\bmod M$ requires a carry. For the second sum pair $k\mapsto -k\bmod M$ with $a\mapsto-a$. The radial numerator contributes a minus sign, which cancels the conjugation of $-i$. Absolute convergence justifies all permutations.

## Integer grouping

For the first sum set $x=Ma+j,\ y=Mt+k,\ n=x^2+y^2$. If $W=u+iv$, the real contribution is
$$
   \frac{ux-vy}{4n}\exp(-\pi n/M^2).
$$
For the second sum take $q=a^2+t^2,\ r=(ja+kt)\bmod M$. The real contribution is
$$
   \frac{(ut+va)\cos(2\pi r/M)+(ua-vt)\sin(2\pi r/M)}{4Mq}\exp(-\pi q).
$$
Terms with zero denominator are zero by definition. Grouping by $n$ or by $(q,r)$ therefore needs integer arithmetic only.

## Truncation

Both sums use $\max(|a|,|t|)\le B$. Outside that square, for either $z=p+s$ or $z=p$, put $Q=|z|^2$. Then $Q\ge B^2$, since one integer coordinate has absolute value at least $B+1$ and the associated shift lies in $[0,1)$. Also $Q\ge |a|+|t|-4$, by $|x|\le (x+c)^2+2$ for $0\le c<1$. Using $\pi\ge 3$ and $e^1\ge 2$ gives
$$
   \exp(-\pi Q)\le 16\,2^{-2B^2}\,2^{-|a|-|t|}.
$$
The sum over all lattice points of the last geometric weight is $3^2=9$. A nonzero shifted radius is at least $1/M$ and an unshifted one at least 1. Hence each shift costs at most $144(M+1)2^{-2B^2}$, before applying its character and prefactor. Summing over the $M^2$ shifts and using $|W|\le1$ bounds the whole truncation error by
$$
   36 M(M+1)2^{-2B^2}.
$$
The Python cutoff ensures this radius is less than $2^{-h-3}$.

## Rounding and termination

Grid arithmetic rounds down on the left and up on the right. The existing enclosure library implements Machin's formula for $\pi$ and range-reduced Taylor bounds for the real exponential. For the additional sine and cosine enclosures, reduce by conjugation to an argument in $[0,\pi]$. Every real derivative of each function has magnitude at most 1. After terms through degree $n-1$ the absolute Taylor remainder is therefore at most $4^n/n!$. Stop once this is below one grid unit and widen by one unit.

At each fixed input the integer grouping is finite. For these finite arguments each rounded interval converges as the working precision increases. For the trigonometric recurrence the number of terms at precision $p$ is $O(p)$ since the ratio $4/(n+1)$ is at most $1/2$ from $n=7$ on. The width introduced per step is at most $O(p2^{-p})$, since argument errors from Machin's formula are $O(p2^{-p})$, the interval argument is eventually bounded by 4 and the term widths are contracted by at least $1/2$ after the first seven steps. Even the crude total $O(p^2 2^{-p})$ tends to zero. The two final outward roundings at precision $h+6$ increase the width by at most $2^{-h-5}$. Thus doubling the working precision eventually achieves the requested width.

## The two searches

The [decision procedure](../algorithms/triangle_search.py) first computes $n=dk^2$. For coprime positive integers $u>v$, write $A=uv(u^2-v^2)$. The Pythagorean sides $u^2-v^2,2uv,u^2+v^2$ scale to area $n$ exactly when $dA$ is an integer square. The rational multiplier is $dk/\sqrt{dA}$. Conversely any rational witness $(a,b,c)$ gives such a parameter by writing $b/(a+c)=v/u$ in lowest terms.

Stage $j\ge0$ visits the new values of $u$ up to $64\cdot2^j$. Upon finding a witness it returns the actual sides. Otherwise it computes the interval at $h=12+2j$ and returns a negative answer only if zero is excluded. Each stage is finite. By the triangle–rank equivalence and (R), the central value vanishes exactly for an affirmative instance. In that case a witness eventually occurs. Otherwise a sufficiently narrow interval excludes zero. Positive records can be checked by the two equations and positivity alone. Negative records are verified by recomputing the interval.

## Relation to the Lean proofs

[The formal lattice tail](../lean/A3/Tail.lean) bounds the same omitted sums. [The interpreter search](executable.md) uses this bound with direct rational disks. The grouped Python evaluator and its optimizations are separate implementations.

## Cross-checks

The four unittest cases cover input checking, Jacobi values by independent enumeration of squares, phase bounds by identities, and intervals for 18 squarefree inputs across all six residue classes. The comparison uses the separate Euler and derivative algorithm, including inference of the signed conductor, and rescales its completed value by $2\pi/\sqrt N$. The two intervals intersect for every tested input at $h=24$. Tests include $34$ and $41$, whose signed levels have positive sign and whose central enclosures contain zero.
