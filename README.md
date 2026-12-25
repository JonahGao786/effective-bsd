# Finite certificates for Mordell–Weil rank and the congruent number problem

**MINGZE GAO**<br>
Mathematical proof and Lean formalization by GPT-6.3 Astra in Codex

[Research paper](paper/EffectiveBSD.pdf) · [LaTeX source](paper/EffectiveBSD.tex) · [Verification status](STATUS.md) · [Sources](references/README.md) · [DOIs and archived revisions](ARCHIVE.md)

This repository gives exact congruent-number tests and a way to certify Mordell–Weil rank by counting distinct rational classes. Two rank programs produce finite certificates for a rational Weierstrass equation. One determines the signed conductor. The other works with good traces alone. The manuscript gives the proofs and specifies the upstream inputs. The Lean formalization is partial.

## What was already known

OpenAI's [Family 386 rank preprint](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) already gives Tunnell's criterion in Corollary 16.7 and a terminating rank and basis algorithm over the rationals in Corollary 16.9. We use these announced results as cited inputs. We have not independently verified the preprints or replayed their full Lean proofs. The manuscript has not been peer reviewed.

## Computing rank in Lean

The [uniform rank theorem](lean/EffectiveBSD/Small/General.lean) proves

```lean
theorem computable_code_rank (bsd : BSD.MainStatement) (hmod : XL.Modularity) :
    Computable codeRank
```

The companion `rank_algorithm` identifies the value on every nonsingular rational long Weierstrass equation with the integer-module rank of its group of points. The two mathematical premises are [rank equality](lean/OAI/NumberTheory/BSD/Statement.lean) and [modularity](lean/OAI/NumberTheory/RankCircuits/XL/Modularity.lean). The proof constructs the entire computability argument, including a [level bound](references/level.md), prime counts, higher moments and finite tests modulo doubling. It takes no algorithmic inputs. The [standalone verification](verification/lean/README.md) excludes the proofs of the two premises.

The same inputs suffice for [rational-angle decision and witness production](lean/EffectiveBSD/Small/Angles.lean). [Complete torsion enumeration](references/torsion.md) needs neither input. The [formalization guide](references/rank-lean.md) maps the steps to their Lean statements.

## Deciding congruent numbers in Lean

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

The paper gives a separate [algebraic stopping argument](references/kummer.md) for abelian varieties over number fields. Lean proves the Kummer cardinality identities and the computable search from exact Selmer orders and point data. The effective construction of general Selmer groups remains on paper.

## What the programs do

Python 3.10 or newer is sufficient. From the repository root, run

```sh
python -B -m algorithms.congruent 1 6 12 24 34 41 45 218
python -B -m algorithms.fibers 0 0 0 -36 0 --height 20
python -B -m algorithms.fibers 0 1 1 -2 0 --height 25
python -B -m algorithms.rank 0 1 1 -2 0
python -B -m algorithms.moments 0 -1 1 0 0
python -B -m algorithms.recovery --omit 2 0 0 1 0 -7
python -B -m algorithms.trace_rank --verify verification/examples/trace11.json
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
* [recovery.py](algorithms/recovery.py) reconstructs the conductor, sign and every omitted Euler polynomial by [reversing the omitted factors](references/recovery.md). It also supports a trace oracle without a curve equation.
* [trace_rank.py](algorithms/trace_rank.py) takes a [finite table of good traces](references/traces.md) for a promised curve and returns a matching model and a rank certificate. The verifier proves realizability and the same rank for every realization under the cited inputs.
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

The [verification guide](verification/README.md) describes the certificate replays, database comparisons and independent numerical checks. The [Lean package](lean/README.md) also proves the triangle–rank equivalence, a primitive recursive witness test and the arithmetic of the finite counts. The analytic identity behind the squarefree Tunnell criterion remains external. The standalone proof covers rank computability under the two indicated statements.

The original manuscript and software are provided under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for verification tools, the [MIT-licensed port](licenses/Cabrera-MIT.txt), and other source credits. The [upstream audit](verification/upstream/README.md) checks pinned source files and their imports. The standalone Lean proofs do not import comparator challenges.
