# Effective rational torsion

The namespace is `EffectiveBSD.RationalPoints`. The algorithm is specified in [TorsionEnumeration](../lean/EffectiveBSD/RationalPoints/TorsionEnumeration.lean). See also the [quartic identities](../lean/EffectiveBSD/RationalPoints/LongQuartics.lean) and the [tests](../lean/EffectiveBSD/RationalPoints/TorsionChecks.lean). The theorem uses no hypothesis about the rank, analytic continuation, reduction, torsion classification or the Birch–Swinnerton-Dyer conjecture.

## Public statements

For any rational long Weierstrass model `m` with `[(curve m).IsElliptic]` the following results hold.

- `torsion_bound` bounds both the reduced numerator in absolute value and the denominator of the original abscissa by `torsionBound m`.
- `torsionCodes m` is an executable list. `torsionCodes_sound` proves that every output code represents the point returned by `readPoint`. `torsionCodes_nodup` proves the decoded points have no duplicates.
- `mem_torsionCodes_iff` identifies the represented points with exactly those killed by some strictly positive natural number.
- `torsionCount_eq` equates the list length with the cardinality of the full rational torsion subgroup.
- `isTorsionCode_iff` decides finite order for each code representing an actual point.
- `extraTorsion_iff` decides whether a torsion point exists with nonzero double.

The corresponding functions have unconditional `Primrec` or `Primrec₂` proofs on all input codes. The semantic equivalences assume nonsingularity. A singular input still runs to completion.

## Proof

Let d be the product of the input coefficient denominators. The integral model W has coefficients scaled by d, d², d³, d⁴ and d⁶. Write X=d²x for its abscissa. For X=p/q in lowest terms set H=max(|p|,q), and use H=1 at infinity. The integral duplication forms are

    F = p⁴ − b₄p²q² − 2b₆pq³ − b₈q⁴,
    G = 4p³q + b₂p²q² + 2b₄pq³ + b₆q⁴.

Here b₂, b₄, b₆ and b₈ are the invariants of W. Four explicit cubics in `LongQuartics` give

    U₁F + V₁G = Δp⁷,
    U₂F + V₂G = Δq⁷.

For a=b₂, b=b₄, c=b₆ and e=b₈, the coefficients in order p³, p²q, pq², q³ are

    U₁ = (Δ, 4(abe − ac² − ce), −ace + 12b²e − 11bc², 6bce − 6c³),
    V₁ = (−abe + ac² + ce, −ace + 5b²e − 4bc², −ae² + 13bce − 12c³, 6be² − 6c²e),
    U₂ = (0, −48, −8a, a² − 32b),
    V₂ = (12, −a, −10b, ab − 27c).

The identities follow by expansion using 4e=ac−b². In particular, no division by 2 or 3 in a residue field occurs.

Write C for the greater of the two sums of absolute coefficients of Uᵢ and Vᵢ. For reduced coordinates (r,s) of the double, including (1,0) for infinity, the forms satisfy (F,G)=t(r,s) with t integral. Coprimality of p⁷ and q⁷ shows that t divides Δ. Since Δ is nonzero, taking absolute values and cancelling gives H(P)⁴ ≤ C H(2P). At a maximum among the multiples of a torsion point this implies H³ ≤ C. Five applications of t ↦ ⌊√⌊√(Ct)⌋⌋ starting at C preserve every positive H with H³ ≤ C. This computes the search limit L and yields d²L as a bound on the original reduced abscissa.

The denominator q of X is always a square. If the corresponding ordinate is r/s in lowest terms, clearing the equation gives q²(qr²+sB)=s²A for integers A,B with gcd(A,q)=1. Thus q divides s. Putting s=qt gives q divides t² and t divides q. Substitution then gives t² divides q. This yields q=t² without excluding any prime or requiring a minimal model.

For each signed numerator −L through L and each positive square denominator at most L, the algorithm undoes the scaling and checks the two candidate ordinates on the original model. It adds the identity and removes duplicate points by rational equality. In each subsequent pass it deletes points whose double is absent. A torsion orbit never leaves the initial list. If L₀ is the number of distinct candidates, a survivor of L₀ rounds has L₀+1 successive doubling iterates in that list, counting the initial point. A repeated iterate supplies a strictly positive annihilator. No unbounded search or test for equality of real numbers enters this argument.

## Scope and examples

The direct coordinate search visits exactly (2L+1)⌊√L⌋ rational input pairs before removing duplicates. A large nonminimal equation or unreduced input denominators may still produce a large box. The algorithm proves effectiveness without claiming a practical complexity bound.

The executable guards cover y²=x³−x, y²=x³+1, y²+y=x³−x², y²+y=x³−x, y²=x(x−1)(x+3) and y²=x³−x/2. The respective torsion counts are 4, 6, 5, 1, 8 and 2. The fifth curve contains the order-four point (3,6).
