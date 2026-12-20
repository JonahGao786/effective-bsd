# Status of version 0.1.0

## Paper

The rank search and the torsor application over number fields take the finiteness theorem in the [Family 386 Sha paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) as an external input for termination. The arithmetic stopping inequality is valid before invoking that theorem. Finiteness at the one selected prime suffices. The analytic alternative and Tunnell converse use the [rank paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf). The rank paper already includes the two headline consequences in §§16.4–16.5. The arithmetic derivations and tests in this repository are independent work on these consequences.

The upstream release is an announcement with accompanying manuscripts and Lean sources. We checked the pin, the relevant statements and scope. There is no claim here of independent verification of those entire proofs, peer review, or a priority result.

## Software

| Component | Evidence and limit |
| --- | --- |
| Exact signed representation counts | Executable, checked against independent boxes and a truncated series through 999 |
| Rational halves and lower bounds | Executable on rational Weierstrass equations. Small examples and independent group-law tests |
| Consecutive Selmer orders | Executable comparison and abstract reconstruction with externally supplied exact orders and class counts |
| Selmer computation for general inputs | A cited effective algorithm. No implementation supplied |
| Derivative enclosures | Error bounds and a finite quadrature procedure in the paper |
| Genus-one decision | Proof and algorithm on paper |

## Formalization

This release makes **no claim of an end-to-end Lean theorem**. The planned order is to verify the finite counting procedure, the triangle and curve correspondence, the stopping inequality, then the mathematical inputs and effective interfaces. A formal implication with external hypotheses will be reported separately from a theorem that discharges them. The availability of an abstract Selmer group or a classical decision instance cannot establish computability.

The selected dependency pins and the implementation paths are in [the source notes](references/README.md). Comparator challenge declarations are statements with placeholders. They are excluded as proof dependencies. Local checking of derived results will be reported separately from any full upstream replay.
