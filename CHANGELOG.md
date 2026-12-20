# Release history

## 0.5.1 · 2026-12-20

* Provide the [compiled residue proof and replay instructions](verification/a1/REPLAY.md). The original 14 parts match the hashes in the version 0.5.0 ledger. A small index contains the final theorem.
* Record the Lean4Lean replay of the original declarations and the native kernel replay of a copy with two unfolding hints adjusted. Include a [direct dependency table](verification/a1/records/proof-edges.tsv) and a [consistency check](verification/a1/check_replay.py).
* Check the theorem constant and proof body against a [statement written using only Lean's Init](verification/a1/Target.lean). Compare the 1,932 underlying declarations with the installed library.
* Compare all 460,736 declarations of the complete interchange file with the original proof and kernel-generated recursors. Record the [Nanoda](verification/a1/records/nanoda.txt) and [con-leche](verification/a1/records/con-leche-json.txt) results.
* Test the finite Fourier transform at 274,928 frequencies and compare 1,823 good-prime traces. The [program](verification/a1/check_signs.py) uses exact arithmetic.
* Preserve the original note and the verification scope of the broader project.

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
