# Status of version 0.5.0

## Paper

The rank search and the torsor application over number fields take the finiteness theorem in the [Family 386 Sha paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) as an external input for termination. The arithmetic stopping inequality is valid before invoking that theorem. Finiteness at the one selected prime suffices. The analytic alternative and Tunnell converse use the [rank paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf). The rank paper already includes the two headline consequences in §§16.4–16.5. The paper develops the finite certificates and algorithms for these consequences, including an alternative rank search that discards every prime dividing an integral discriminant.

The upstream release is an announcement with accompanying manuscripts and Lean sources. We checked the pin, the relevant statements and scope. There is no claim here of independent verification of those entire proofs, peer review, or a priority result.

## Software

| Component | Evidence and limit |
| --- | --- |
| Exact signed representation counts | Executable, checked against independent boxes, a truncated series and a divisor-sum computation through ten million |
| Rational halves and lower bounds | Executable on rational Weierstrass equations. Small examples and independent group-law tests |
| Consecutive Selmer orders | Executable comparison and abstract reconstruction with externally supplied exact orders and class counts |
| Selmer computation for general inputs | A cited effective algorithm. No implementation supplied |
| Rational rank | Standard Python generating and verifying finite certificates using the announced rank identity and modularity. Six examples of ranks 0 through 5 |
| Rank from good traces | [Incomplete Mellin moments](references/moments.md) computed by logarithmic trapezoidal quadrature. Examples with absolute discriminants 11 and 37 |
| Reconstruction of omitted data | [Two algorithms](references/recovery.md) recover the conductor, sign and local polynomials from good traces of a promised curve. One computes a predetermined cutoff |
| Rank from a finite input table | [Sturm-bound search](references/traces.md) with two verified examples. The search assumes the table is realizable. Extensions and Galois characters are treated on paper |
| Derivative enclosures | Integer dyadic arithmetic, arbitrary order, explicit Fourier and Taylor tails. Checked separately by decimal quadrature |
| Local data | Tested against 64,687 models, 1,632,716 traces and 971 signed levels |
| Basis, torsion, membership, saturation, regulator | [Seven certificates](verification/README.md) from rank 0 to 5. The 2,217-curve comparison takes ranks from the tables. Number-field generalization on paper |
| Tunnell-free triangle decision | [Python search](algorithms/triangle_search.py) with a geometric witness or certified central nonvanishing by the Gaussian formula and (R) |
| Rational cosines | [General solver](algorithms/angles.py) including torsion. A separate four-angle implementation needs the Im–Shin article for the input tables |
| Genus-one decision | Proof and algorithm on paper |

## Formalization

The [Lean package](lean/README.md) proves mathematical implications with the following explicit inputs.

| Conclusion | Inputs still required |
| --- | --- |
| Primitive recursive signed counts, equality with the integer representation counts, square scaling and the positive residue test for the Boolean function | None |
| Triangle–rank equivalence and uniform Gaussian central-value approximation | No rank assumption. The approximation specifies the value for any entire function with the stated Euler product |
| Central zeros in classes 5, 6 and 7 modulo 8 for squarefree inputs | None |
| Actual congruence in these three classes, including nonsquarefree inputs | The pinned lower rank inequality |
| Turing decidability of the rational triangle predicate on all naturals | The pinned rank theorem, or just a pointwise central criterion on the squarefree family |
| Termination and correctness of [the executable Lean solver](lean/Executable/Decide.lean) | The pinned rank theorem. The interpreter takes no proof arguments |
| Equivalence with the finite Tunnell test | Tunnell's vanishing identity and the rank theorem, or the squarefree criterion itself |
| Primitive recursive rational point, doubling, two-torsion and retained Euler coefficient algorithms | None |
| [Uniform rank algorithm](lean/EffectiveBSD/Small/General.lean) on every nonsingular rational Weierstrass model | Precisely the pinned rank statement and [modularity](lean/OAI/NumberTheory/RankCircuits/XL/Modularity.lean). No interval procedure or level bound supplied |
| [Rational-angle decision and witness production](lean/EffectiveBSD/Small/Angles.lean) | The same rank and modularity inputs. Covers the signed Fujiwara convention |
| [Full rational torsion](lean/EffectiveBSD/RationalPoints/TorsionEnumeration.lean) and extra-torsion tests | No mathematical premise beyond nonsingularity for the semantic statements. The code is primitive recursive |
| [Four Im–Shin angles](lean/EffectiveBSD/Angles/ImShin.lean) and [an infinite family](lean/EffectiveBSD/Angles/Wide.lean) | The geometric rank criteria need no rank theorem. The special theta series identities remain external |
| Computability of rank for rational long models by completed derivatives | The rank theorem and uniform signed enclosures of the completed derivatives |
| Computability of rank by dyadic descent on those models | The two upstream abelian-variety propositions, a point-group comparison and uniformly computable orders of the dyadic Selmer groups |
| Rank and the order of a specified primary part of Sha for a family of abelian varieties | Finite generation, finiteness of the relevant primary part and the effective arithmetic data in the [theorem](lean/EffectiveBSD/Kummer/PrimeSearch.lean) |

The [separate integration file](verification/upstream/WithFamily.lean) imports the actual rank and modularity implementations. It is outside the standalone audit. The audit checks implications, including their hypotheses. It does not replay the full upstream proof of rank or Sha finiteness, prove Tunnell's theorem, or verify the Python implementations. The [proof record](verification/lean/README.md), [source audit](verification/upstream/README.md) and [literature notes](references/README.md) have separate scopes. Comparator challenge placeholders are excluded.
