# A refinement at 2

This supplement sharpens the exponent bounds $11,5,2$.
It shows how the same assumptions lead to $8,5,2$ and hence to
$N\mid 1728D^2$. The [integral calculation](level-linear.md) sharpens the bound further. We use the
conventions and numbered identities in [the first argument](level.md).
The [Lean argument](../lean/EffectiveBSD/Level/SharpDyadic.lean) proves
`EffectiveBSD.Level.Dyadic.no_512`. [SharpAssembly.lean](../lean/EffectiveBSD/Level/SharpAssembly.lean)
discharges its Galois input and proves the absolute discriminant bound.

Suppose $N=512M$, $M>0$, put $T=32M$, and write
$$
 g_x=f|L(Tx), \quad B(x)=b_1(x),\quad
 U_j=U(j/16),\quad \xi=e(1/16).
$$
Parameters on $g_x,B(x),f|U_j$ are taken modulo 16. At modulus
8 and step $2T$ the preceding primitive character argument applies.
Thus for an odd $u$ we have $B(2x)=\xi^{2ux}$. The challenge is to
control the odd arguments without assuming that $16^3$ divides $N$.

All even coefficients of $f$ are zero, so $f|U_8=-f$.
The commutator with $L(Tx)$ is in $\Gamma_0(N)$, since $4\mid T$
and $2N\mid T^2$. Hence $g_x|U_8=-g_x$ and its even coefficients
vanish too. Formula (4) of the main proof uses only $N\mid T^2$.
For each odd $n$, substitute $n^{-2}x\bmod16$ for its argument to get
$$
 b_n(x)=a_n B(n^{-1}x).
 \tag{6}
$$
In particular $g_2=f|U_{2u}$, because $n^{-1}\equiv n\bmod8$.

## Transport by two

For all $j,y$, set $a=1+2Mjy$ and $j'\equiv j/a\bmod16$.
The matrix identity needed below is
$$
 (f|U_j)|L(Ty)=g_{ay}|U_{j'}.
 \tag{7}
$$
Indeed the correction $U_jL(Ty)U_{-j'}L(-Tay)$ has upper right
entry $(j-aj')/16$ and lower left entry
$Ty(1-a(1-2Myj'))$. Both are integral and the latter is divisible by
$16T=N$. The diagonal entries are integral as well and its determinant
is one. Here the subscript on $U_j$ includes the denominator 16.

For $j=2u$ and $y$ odd, $ay\equiv y+4Mu$ and
$j'\equiv2u-8M\bmod16$. By (7), the first coefficient of
$g_{2+y}=g_2|L(Ty)$ gives
$$
 B(y+2)=\xi^{2u-8M}B(y+4Mu).
$$
Set $t=u+2M$. The congruence
$2t(1-2Mu)\equiv2u-8M\bmod16$ follows from $u^2\equiv1\bmod8$
and $M^2u\equiv M\bmod2$. Hence $B(y)\xi^{-ty}$ is invariant,
on odd residues, under translation by $2(1-2Mu)$, which generates
the even subgroup. For a constant $C$ we have
$$
 B(y)=C\xi^{ty}\qquad(y\ \text{odd}).
 \tag{8}
$$

## The normalization of the constant

Put $\beta=\xi^2+\xi^{-2}$. It is nonzero, since otherwise
$\xi^4=-1$ would give $\xi^8=1$. For odd $n$, the four cases
modulo 8 give
$$
 \beta\xi^{t(n^{-1}-n)}=\xi^{2n}+\xi^{-2n}.
$$
Both sides are $\beta$ for $n\equiv\pm1\bmod8$ and $-\beta$
for $n\equiv\pm3\bmod8$, using only $\xi^8=-1$. Combining (6), (8) and the even vanishing yields
$$
 \beta g_1=C\bigl(f|U_{t+2}+f|U_{t-2}\bigr).
$$
Apply $L(T)$ and take first coefficients using (7). For $s=\pm1$
put $j=t+2s$, $a=1+2Mj$, $j'\equiv j/a\bmod16$.
The contribution from this translate, before the outer factor, is
$\xi^{j'}B(a)=C\xi^{j'+ta}$. We claim
$$
 j'+ta-2u\equiv 2s-4M^2s\pmod{16}.
$$
To verify it, expand
$j'\equiv j-2Mj^2+4M^2j^3-8M^3j^4$, use $j^2\equiv1\bmod8$
and $t^2\equiv1\bmod8$, and substitute $j=t+2s,\ t=u+2M$.
After subtracting the right side the remainder modulo 16 is
$4M(1+sM)(1+su)$, divisible by 16. The residues for the two signs
are therefore $2,-2$ in some order. Consequently
$$
 \beta\xi^{2u}=\beta B(2)=C^2\xi^{2u}(\xi^2+\xi^{-2})=C^2\beta\xi^{2u}.
$$
In particular $C=\pm1$.

## Contradiction

Take an automorphism $\sigma$ of $\mathbf C$ with
$\sigma(\xi)=\xi^3$. Its character at modulus $N$ reduces to
3 modulo 16. The same width-$N$ Galois calculation as in the main
proof gives $B(1)=\sigma(B(3))$. But (8) gives instead
$\sigma(B(3))=C\xi^{9t}=-C\xi^t=-B(1)$, impossible since $C=\pm1$.
Thus $512\nmid N$. The bound $8$ at 2 agrees with the sharper
newform bound mentioned in the historical note in the main proof.
