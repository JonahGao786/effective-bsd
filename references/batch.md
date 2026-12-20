# Exact computation on an interval

For all n between 1 and N, the program computes signed Tunnell coefficients on their squarefree parts. A positive answer means the coefficient is zero. Interpreting this as existence of a triangle uses precisely the rank input in the paper. The computations provide reproducibility checks and carry no claim of a record.

## Four packed products

Put \(G_i=[q^{8i+1}]g\) for Tunnell's binary theta series. For each odd \(y>0\) exactly one of \(y,-y\) is \(1\bmod 4\). Add 1 at \(i=(y^2-1)/8\) and \(2(-1)^z\) at \(i+z^2\) for \(z>0\), up to the truncation index. This constructs \(G\) with signed coefficients.

For \(t=2,4\) and \(\epsilon=0,1\), write
\[
 H_{t,\epsilon}(u)=
 \sum_{\substack{x\in\mathbf Z\\ x\equiv\epsilon\bmod 2}}
 u^{t(x^2-\epsilon)/8}.
\]
The exponent is integral because \(4\mid x^2\) for even x and \(8\mid x^2-1\) for odd x. With \(G(u)=\sum_iG_i u^i\), one has
\[
 [q^{8i+1+t\epsilon}]g(q)\theta_t(q)
       =[u^i]G(u)H_{t,\epsilon}(u).
\]
All other residues give zero. Put the answers at indices \((t/2)(8i+1+t\epsilon)\). These four disjoint index progressions cover every possible nonzero coefficient required at squarefree indices.

For one truncated product of length L choose \(b=\max(0,-\min_{i<L}G_i)\), put \(A_i=G_i+b\), and let \(H_i\) denote the coefficients of the corresponding H for \(0\le i<L\). All entries are nonnegative. Use a whole-byte radix \(B=256^w>(\max_i A_i)\sum_i H_i\). Every coefficient of the full finite product lies in \([0,B)\). Thus no carry occurs in \(A(B)H(B)\). Reading digit i for \(i<L\) and subtracting \(b\sum_{j=0}^i H_j\) recovers the signed coefficient. This is Kronecker substitution with an additive correction.

For each \(k=2,\ldots,\lfloor\sqrt N\rfloor\), in increasing order of multiples n of \(k^2\), set \(V_n=V_{n/k^2}\). For prime k, the smaller index has already been processed in the pass, so every possible power of \(k^2\) disappears. Composite passes leave the values unchanged since each of their prime factors has already been processed. Induction gives the required coefficient on the squarefree part.

The binary series preparation uses \(O(N)\) arithmetic operations by the rectangular bounds on y,z. The square-removal passes make at most \(N\sum_{k\ge2}k^{-2}=O(N)\) assignments. The radix has \(O(\log(2N))\) bits since each input coefficient and the sum of the H coefficients are \(O(\sqrt N)\). Packing and unpacking use linear passes over the byte arrays. In addition to four integer products of \(O(N\log(2N))\) bits the algorithm takes \(O(N)\) operations on \(O(\log(2N))\)-bit values. Runtime depends on the integer multiplication implementation.

## Independent divisor check

For odd \(u>0\), set \(b_t(u)=\tfrac12\#\{(x,y)\in\mathbf Z^2:tx^2+y^2=u\}\). Then
\[
 b_2(u)=\sum_{d\mid u}\chi_{-8}(d),\qquad
 b_4(u)=\sum_{d\mid u}\chi_{-4}(d).
\]
For \(t=2\) factor norms in \(\mathbf Z[\sqrt{-2}]\). Each split prime of exponent e contributes \(e+1\) choices, each inert prime contributes one choice for even e and none for odd e. The two units cancel the factor \(1/2\). For \(t=4\), use Gaussian integers, where there are four units. For odd u exactly one of the two coordinates is even. Restricting the first coordinate to be even halves the count, and the displayed normalization halves it again. Both rings are norm Euclidean by rounding each coefficient to the nearest integer. Splitting for odd primes is given by the indicated quadratic characters. The local counts multiply to the divisor sums.

The independent program sieves these sums, using positive cases \(d\equiv1,3\bmod8\) and \(d\equiv1\bmod4\) respectively. It then adds \(b_t(u)\) at m=u and \(2(-1)^z b_t(u)\) at \(m=u+8z^2\) for positive z. A separate pass uses the largest square divisor of each n and the original, unchanged array. This checks the signed coefficients themselves, including their magnitudes and signs.

## Reproduction

From the repository root run the following.

~~~sh
python algorithms/congruent_batch.py 1000000
python -m scripts.check_batch 1000000
python -m unittest discover -s tests -p test_congruent_batch.py -v
~~~

The two calculations agreed on all 1,000,000 signed coefficients. Of the first million inputs, 553,177 have zero coefficient and 446,823 have nonzero coefficient. The SHA-256 digest of a million bytes, in increasing order starting with n=1, with byte value 1 for zero coefficient and 0 otherwise, is

~~~text
9ce6a257f860a04c33ff343ebf99b57ed6f7b206cf4ebd50d61a4cf93af92bc6
~~~

An additional comparison checked every entry against positivity of the ranks in Randall L. Rathbun's [LMFDB congruent-number data](https://www.lmfdb.org/EllipticCurve/Q/CongruentNumbers). The [CN.rank file](https://www.lmfdb.org/EllipticCurve/Q/CongruentNumbers?filename=CN.rank) has SHA-256 bc2df445347c0ee2fb714738359d27344da7ee04f20cb6b49509722c689e2d86. The 1,000,000 rows agreed, with counts 446,823, 497,599, 53,153, 2,394 and 31 for ranks 0 through 4. The rank data serve as a comparison only. Download the file separately and run the following to repeat this optional check.

~~~sh
python -m scripts.check_batch 1000000 --lmfdb CN.rank
~~~

The larger self-contained check uses `python -B -m scripts.check_batch 10000000`. The two signed arrays agreed at every index. The count was 5,410,361 zeros and 4,589,639 nonzeros. The SHA-256 of the decision bytes was `18d006923663a4362f435a9b2cf528913e718b48f8921e2936b919179d7c1a19`.

## Prior work

Eric Bach and Nathan C. Ryan, [Efficient verification of Tunnell's criterion](https://doi.org/10.1007/BF03167537), Japan J. Indust. Appl. Math. 24 (2007), 229–239, especially §3, treat binary representation counts and faster methods for a single input. William B. Hart, Gonzalo Tornaría and Mark Watkins, [Congruent number theta coefficients to 10¹²](https://doi.org/10.1007/978-3-642-14518-6_17), ANTS IX, LNCS 6197 (2010), 186–200, report a much larger computation via multiplication of theta series. Joel Cruz Cabrera's [certification project](https://github.com/joelcanary/congruent-numbers-certified/tree/80a7cec0fbef66c1b50d9b70898d8be32a940eef) reports Lean triangle certificates for 553,177 inputs up to one million.
