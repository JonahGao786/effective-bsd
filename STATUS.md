# Status of version 0.3.0

## Paper

The rank search and the torsor application over number fields take the finiteness theorem in the [Family 386 Sha paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) as an external input for termination. The arithmetic stopping inequality is valid before invoking that theorem. Finiteness at the one selected prime suffices. The analytic alternative and Tunnell converse use the [rank paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf). The rank paper already includes the two headline consequences in §§16.4–16.5. The arithmetic derivations and tests in this repository are independent work on these consequences.

The upstream release is an announcement with accompanying manuscripts and Lean sources. We checked the pin, the relevant statements and scope. There is no claim here of independent verification of those entire proofs, peer review, or a priority result.

## Software

| Component | Evidence and limit |
| --- | --- |
| Exact signed representation counts | Executable, checked against independent boxes, a truncated series and a divisor-sum computation through ten million |
| Rational halves and lower bounds | Executable on rational Weierstrass equations. Small examples and independent group-law tests |
| Consecutive Selmer orders | Executable comparison and abstract reconstruction with externally supplied exact orders and class counts |
| Selmer computation for general inputs | A cited effective algorithm. No implementation supplied |
| Rational rank | Standard Python generating and verifying finite certificates using the announced rank identity and modularity. Six examples of ranks 0 through 5 |
| Derivative enclosures | Integer dyadic arithmetic, arbitrary order, explicit Fourier and Taylor tails. Checked separately by decimal quadrature |
| Local data | Tested against 64,687 models, 1,632,716 traces and 971 signed levels |
| Basis, torsion, membership, saturation, regulator | [Seven certificates](verification/README.md) from rank 0 to 5. The 2,217-curve comparison takes ranks from the tables. Number-field generalization on paper |
| Tunnell-free triangle decision | [Python search](algorithms/triangle_search.py) with a geometric witness or certified central nonvanishing by the Gaussian formula and (R) |
| Rational cosines | [General solver](algorithms/angles.py) including torsion. A separate four-angle implementation needs the Im–Shin article for the input tables |
| Genus-one decision | Proof and algorithm on paper |

## Formalization

The [standalone Lean proofs](lean/README.md) verify the primitive recursive counts, their equality to the signed integer representations, square reduction, coefficient normalization and the affirmative Boolean test in the three specified residue classes. They verify square scaling of actual rational triangles. The equivalence of the Boolean test with a triangle still requires the **squarefree criterion**, or the Tunnell vanishing identity and the rank statement.

The local proofs include the full point–triangle–rank equivalence for positive inputs. For squarefree inputs congruent to 5, 6 or 7 modulo 8, Lean constructs an entire function matching the specified Hasse–Weil Euler product and proves its central zero. The derived triangle theorem for the three residue classes, including nonsquarefree inputs, has just the rank lower inequality as a mathematical premise. Its proof does not need Tunnell. A separate search theorem takes central nonvanishing semidecision and the rank equality as premises. The [upstream integration file](verification/upstream/WithFamily.lean) requires the full upstream library and is outside this audit.

The descent step is primitive recursive. The proof of uniform rank computability takes the arithmetic cardinal identities, eventual exhaustion and stabilization, and computable data as hypotheses. No end-to-end formal verification of either headline theorem or of the Python implementation is claimed.

The selected dependency pins and the implementation paths are in [the source notes](references/README.md). Comparator challenge declarations are statements with placeholders. They are excluded as proof dependencies. The [86-target checker record](verification/lean/README.md) and [upstream source audit](verification/upstream/README.md) have separate scopes.
