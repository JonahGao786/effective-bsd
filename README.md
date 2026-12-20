# Finite certificates for Mordell–Weil rank and the congruent number problem

**MINGZE GAO**<br>
Mathematical proof and Lean formalization by GPT-6.3 Astra in Codex

[A1 research note](paper/ResidueA1.pdf) · [Lean theorem](verification/upstream/ResidueA1.lean) · [A1 checks](verification/a1/RESULTS.md) · [Main paper](paper/EffectiveBSD.pdf) · [Project status](STATUS.md) · [Sources](references/README.md) · [Archives](ARCHIVE.md)

## Congruent numbers modulo eight · version 0.5.1

**Every natural number congruent to 5, 6 or 7 modulo 8 is the area of a right triangle with positive rational sides.** For example, the sides 9/2, 20 and 41/2 give area 45.

The [Lean theorem](verification/upstream/ResidueA1.lean) has only the residue hypothesis. It supplies the [Family 386 rank lower bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD.lean) to the [local implication](lean/Family386/Residue.lean). The [audit](verification/a1/records/audit.txt) expands the conclusion and lists the three standard axioms. The [verification guide](verification/a1/README.md) describes the aggregate build and its scope adjustments, declaration checks and a separate ordinary source-build route.

**[Replay the compiled proof](verification/a1/REPLAY.md).** Lean4Lean checked the original files from an empty environment. The Lean kernel rechecked a copy with two unfolding hints adjusted and the same types and proof terms. The checks cover 451,394 declarations, including the proof of the rank lower bound. The [manifest](verification/a1/records/proof-manifest.json) identifies the 14 proof parts and the theorem index. The compiled files are [a separate release asset](https://github.com/JonahGao786/effective-bsd/releases/tag/v0.5.1).

The kernel also checked the proof against a [statement written using core Lean alone](verification/a1/Target.lean). [Nanoda](verification/a1/records/nanoda.txt) and [con-leche](verification/a1/records/con-leche-json.txt) checked the export with all kernel-generated recursors. A [direct con-leche run](verification/a1/records/con-leche-olean.txt) checked the compiled modules. The [replay guide](verification/a1/REPLAY.md) describes both input formats.

The [four-page note from version 0.5.0](paper/ResidueA1.pdf) explains central vanishing, the rank inequality and the triangle construction. [LaTeX source](paper/ResidueA1.tex) · [All versions on Zenodo](https://doi.org/10.5281/zenodo.25436585)

## Broader project

This repository gives exact congruent-number tests and a way to certify Mordell–Weil rank by counting distinct rational classes. Two rank programs produce finite certificates for a rational Weierstrass equation. One determines the signed conductor. The other works with good traces alone. The manuscript gives the proofs and specifies the upstream inputs. The Lean formalization is partial.

## What was already known

OpenAI's [Family 386 rank preprint](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) already gives Tunnell's criterion in Corollary 16.7 and a terminating rank and basis algorithm over the rationals in Corollary 16.9. We use these announced results as cited inputs. We have not independently verified the preprints or replayed their full Lean proofs. The manuscript has not been peer reviewed.

## The separate version 0.4 results

The [Lean decision theorem](lean/A3/Decide.lean) proves

```lean
theorem computable_congruent_direct_of_bsd (bsd : BSD.MainStatement) :
    ComputablePred CongruentNumber
```

The conclusion concerns the actual rational triangle predicate. The only input is the [rank statement](lean/OAI/NumberTheory/BSD/Statement.lean). A uniform [Gaussian approximation](references/computability.md) eventually certifies nonvanishing on every negative instance. A parallel search finds a rational triangle on every affirmative one. It works in all residue classes and avoids Tunnell's theorem. The [separate residue proof](lean/Family386/Residue.lean) uses only the lower inequality. The standalone proof audit excludes the upstream proof of BSD.

A [runnable Lean solver](lean/Executable/Decide.lean) pairs bounded triangle searches with rational disks enclosing the same Gaussian sum. Its input is a natural number. Under the pinned rank statement, `solve_eq` proves that the loop returns a Boolean and `solve_iff` identifies the affirmative answer with the triangle predicate. From the [Lean directory](lean/README.md) after building the package, run

```sh
lake env lean --run DecideCLI.lean solve 0 5 6 7 13 20 34 41 1 2
```

For general rank, Lean now implements [rational point enumeration, doubling fibers and two-torsion](references/point-codes.md). It also proves [the fixed-prime stopping argument](references/kummer.md) using the actual finite Kummer maps and computes [formal Euler coefficients away from the discriminant](references/coefficients.md). The rank theorems still take algorithmic inputs. The [status page](STATUS.md) specifies them.

The paper derives [a second rank algorithm](references/moments.md) using only good primes. It discards all primes dividing an integral discriminant and bounds the resulting Mellin integral without computing the conductor or sign. Both analytic algorithms are implemented in Python.

## What the programs do

Python 3.10 or newer is sufficient. From the repository root, run

```sh
python -B -m algorithms.congruent 1 6 12 24 34 41 45 218
python -B -m algorithms.fibers 0 0 0 -36 0 --height 20
python -B -m algorithms.fibers 0 1 1 -2 0 --height 25
python -B -m algorithms.rank 0 1 1 -2 0
python -B -m algorithms.moments 0 -1 1 0 0
python -B -m algorithms.rank --verify verification/examples/rank3.json 0 0 1 -7 6
python -B -m algorithms.group --verify verification/examples/group-5077a1.json
python -B -m algorithms.triangle_search 6
python -B -m algorithms.angles 1 1 2
python -B -m scripts.check_batch 100000
python -B -m unittest discover -s tests -v
```

* [congruent.py](algorithms/congruent.py) removes square factors and counts ordered, signed triples using integer square roots. For 34 it gives C = 4 and D = 8, hence yes. For 218 it gives C = 4 and D = 20, hence no. The equivalence with a triangle uses Tunnell and the cited rank equality.
* [fibers.py](algorithms/fibers.py) takes the five Weierstrass coefficients in order a1, a2, a3, a4, a6. It tests doubling fibers over the rationals and gives a rigorous **lower bound**. The two examples return at least 1 and at least 2. Use a double dash before coefficients that include negative fractions.
* [rank.py](algorithms/rank.py) searches for the exact rank using modularity and the announced rank equality. The example returns 2. Use `--output example.json` to create a new certificate. The [certificate guide](references/analytic.md) explains what the verifier checks. The [six examples](verification/examples/rank5.json) range from rank 0 to rank 5. Exhaustive point searches and trial division can be expensive.
* [moments.py](algorithms/moments.py) checks the same point classes against an incomplete Mellin moment. See the certificates of [rank zero](verification/examples/moment11.json) and [rank one](verification/examples/moment37.json). The extra Fourier terms can be expensive even for modest discriminants.
* [congruent_batch.py](algorithms/congruent_batch.py) computes a whole initial interval at once. The [two methods](references/batch.md) gave identical signed coefficients on all ten million inputs tested.
* [group.py](algorithms/group.py) verifies the rank and constructs a basis modulo torsion, cyclic torsion generators and optional regulator bounds. The [group guide](references/generators.md) describes coordinates, subgroup membership, saturation, the finite descent proof and a second index test. The [rank-five example](verification/examples/group-19047851.json) needs just 24 affine points up to sign in the final height box.
* [triangle_search.py](algorithms/triangle_search.py) returns rational sides or a nonvanishing certificate from [two Gaussian sums](references/lattice.md). It avoids Tunnell's theorem, sign computation and conductor determination.
* [angles.py](algorithms/angles.py) solves the [prescribed-angle problem](references/angles.md), including rank-zero torsion exceptions. [im_shin.py](algorithms/im_shin.py) separately evaluates the four special theta criteria from the original article.
* [descent.py](algorithms/descent.py) implements a separate algebraic stopping rule on **supplied exact data**. Its tests use synthetic finite abelian groups. The general Selmer computation is a cited algorithm on paper.

## Why the analytic and algebraic rank searches stop

For either analytic algorithm, keep a list of d points independent modulo doubling. Let t be the order of the rational 2-torsion. Then k = max(0, d − log₂ t) is a lower bound for the rank. A nonzero completed derivative or incomplete moment of order k proves an upper bound of k by the rank identity. As the point search exhausts the finite quotient, k eventually equals the rank, so increasing the enclosure precision proves nonvanishing.

Write S(j) for the order of the Selmer group at p^j, with S(0) = 1. Let T count rational p-torsion points, including the origin. If c rational points represent distinct classes modulo p, stop once

```text
p · c · S(j−1) > T · S(j).
```

The ratio S(j)/S(j−1) is p to the rank times two indices of nested torsion groups. The strict inequality forces both indices to be one. Finiteness of the p-primary part of Sha guarantees eventual success. The successive orders and rational torsion counts also give the isomorphism type of this primary part. They provide no bound on the other primes.

For a Tunnell-free decision, apply the rank search to the curve with equation y² = x³ − n²x. The paper gives a separate two-search proof using certified nonvanishing of a central value and enumeration of rational triangles.

## Reproduction and licensing

The [verification guide](verification/README.md) describes the certificate replays, database comparisons and independent numerical checks. The [Lean package](lean/README.md) also proves the triangle–rank equivalence, a primitive recursive witness test and the arithmetic of the finite counts. The squarefree Tunnell criterion and the full computation of rank remain open in this formalization.

The original manuscript and software are provided under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for verification tools, the [MIT-licensed port](licenses/Cabrera-MIT.txt), and other source credits. The [upstream audit](verification/upstream/README.md) checks pinned source files and their imports. The standalone Lean proofs do not import comparator challenges.
