# Release history

## 0.5.0 · 2026-12-20

* Prove the residue theorem for all natural numbers in classes 5, 6 and 7 modulo 8 using the upstream lower bound, with no rank premise in the final statement.
* Add the [A1 note](paper/ResidueA1.pdf), the [two-import theorem](verification/upstream/ResidueA1.lean), an expanded Lean statement check and [verification records](verification/a1/RESULTS.md).
* Keep the general decision procedure and rank results at their previous verification scope.

## 0.4.0 · 2026-12-20

* A Lean theorem proving Turing decidability of the rational right triangle predicate from the pinned BSD rank statement. Analytic nonvanishing is semidecided uniformly using complex Gaussian sums. The proof requires no Tunnell identity.
* A separate executable Lean solver with a finite-stage termination theorem and proofs of correctness for both answers under that statement. The program combines rational disks with an integer triangle search.
* Primitive recursive rational point and doubling algorithms, retained Euler coefficients and a formalization of the fixed-prime rank search with the actual finite Kummer maps. The residual rank hypotheses are listed in [STATUS.md](STATUS.md).
* A second Python rank algorithm. The paper gives the good-prime Mellin method and a logarithmic quadrature with explicit error bounds. Two finite rank certificates and checks through six derivatives accompany it.
* A source inventory for the 21 included Family 386 modules. The external inputs (R) and (F) are still outside the standalone proof audit.

## 0.3.0 · 2026-12-20

* Lean proof of central vanishing for squarefree inputs in classes 5, 6 and 7 modulo 8 with the exact upstream Euler factors. A positive triangle for every input in those classes follows from the rank lower inequality as an explicit premise.
* Lean proofs of the triangle–rank equivalence, semidecidability by a primitive recursive witness test, a two-search decision theorem and two abstract lemmas on generation. The rank theorem itself is a cited input.
* An independent Python triangle search with Gaussian central-value intervals. General rational cosines, exact evaluation of the Im–Shin criteria from the source article and 31 rank-two checks.
* Basis, torsion, membership, saturation and regulator algorithms, with seven group certificates and external comparisons. Effective generation over number fields in the manuscript.
* Source-only rebuild of 40 local Lean modules with an 86-target proof audit. Pinned sources and modification notices for the incorporated Lean material. The byline identifies the model recorded by Codex for this work.

## 0.2.0 · 2026-12-20

* Explicit conductor and sign isolation, arbitrary-order completed derivative enclosures and a one-derivative rank algorithm in the paper and standard Python.
* Certificates for six curves of ranks 0 through 5, a separate decimal quadrature comparison and cross-checks against Cremona's tables.
* A one-modulus algebraic stopping inequality, plus two exact batch computations through ten million inputs.
* Lean proofs of finite representation counts, coefficient normalization, squarefree reduction, residue computations, and the rank search on supplied data. The squarefree Tunnell equivalence and effective arithmetic hypotheses are explicit assumptions of the respective implications.
* Source and dependency inventories at the Family 386 pin. Independent checking of selected local Lean proofs is described in the verification guide.

## 0.1.0 · 2026-12-20

* Eight-page manuscript with the fixed-prime stopping inequality, reconstruction of a specified primary subgroup, varying-prime and analytic alternatives, two triangle tests and the torsor application.
* Exact Python counts and rational doubling fibers, plus the stopping test on supplied descent data.
* Reproduction instructions and a pinned account of the scope of Family 386. No Lean verification claim for these algorithms.
