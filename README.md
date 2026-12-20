# Finite certificates for Mordell–Weil rank and the congruent number problem

**MINGZE GAO** · [Research paper](paper/EffectiveBSD.pdf) · [LaTeX source](paper/EffectiveBSD.tex) · [Verification status](STATUS.md) · [Sources](references/README.md) · [DOIs and archived revisions](ARCHIVE.md)

This repository gives exact congruent-number tests and a way to certify Mordell–Weil rank by counting distinct rational classes. The rank program produces a finite certificate for a rational Weierstrass equation. It computes its own local data, checks the functional equation and rigorously encloses a completed central derivative. The manuscript gives the proofs and specifies the upstream inputs. Mathematical derivations, writing, software and partial Lean proofs were assisted by OpenAI Codex.

## What was already known

OpenAI's [Family 386 rank preprint](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) already gives Tunnell's criterion in Corollary 16.7 and a terminating rank and basis algorithm over the rationals in Corollary 16.9. We use these announced results as cited inputs. We have not independently verified the preprints or replayed their full Lean proofs. The manuscript has not been peer reviewed.

## What the programs do

Python 3.10 or newer is sufficient. From the repository root, run

```sh
python -B -m algorithms.congruent 1 6 12 24 34 41 45 218
python -B -m algorithms.fibers 0 0 0 -36 0 --height 20
python -B -m algorithms.fibers 0 1 1 -2 0 --height 25
python -B -m algorithms.rank 0 1 1 -2 0
python -B -m algorithms.rank --verify verification/examples/rank3.json 0 0 1 -7 6
python -B -m scripts.check_batch 100000
python -B -m unittest discover -s tests -v
```

* [congruent.py](algorithms/congruent.py) removes square factors and counts ordered, signed triples using integer square roots. For 34 it gives C = 4 and D = 8, hence yes. For 218 it gives C = 4 and D = 20, hence no. The equivalence with a triangle uses Tunnell and the cited rank equality.
* [fibers.py](algorithms/fibers.py) takes the five Weierstrass coefficients in order a1, a2, a3, a4, a6. It tests doubling fibers over the rationals and gives a rigorous **lower bound**. The two examples return at least 1 and at least 2. Use a double dash before coefficients that include negative fractions.
* [rank.py](algorithms/rank.py) searches for the exact rank using modularity and the announced rank equality. The example returns 2. Use `--output example.json` to create a new certificate. The [certificate guide](references/analytic.md) explains what the verifier checks. The [six examples](verification/examples/rank5.json) range from rank 0 to rank 5. Exhaustive point searches and trial division can be expensive.
* [congruent_batch.py](algorithms/congruent_batch.py) computes a whole initial interval at once. The [two methods](references/batch.md) gave identical signed coefficients on all ten million inputs tested.
* [descent.py](algorithms/descent.py) implements a separate algebraic stopping rule on **supplied exact data**. Its tests use synthetic finite abelian groups. The general Selmer computation is a cited algorithm on paper.

## How the two rank algorithms stop

For the analytic algorithm, keep a list of d points independent modulo doubling. Let t be the order of the rational 2-torsion. Then k = max(0, d − log₂ t) is a lower bound for the rank. A nonzero completed derivative of order k proves an upper bound of k by the rank identity. As the point search exhausts the finite quotient, k eventually equals the rank, so increasing the enclosure precision proves nonvanishing.

Write S(j) for the order of the Selmer group at p^j, with S(0) = 1. Let T count rational p-torsion points, including the origin. If c rational points represent distinct classes modulo p, stop once

```text
p · c · S(j−1) > T · S(j).
```

The ratio S(j)/S(j−1) is p to the rank times two nondecreasing torsion contributions expressed as indices. The strict inequality forces both indices to be one. Finiteness of the p-primary part of Sha guarantees eventual success. The successive orders and rational torsion counts also give the isomorphism type of this primary part. They provide no bound on the other primes.

For a Tunnell-free decision, apply the rank search to the curve with equation y² = x³ − n²x. The paper gives a separate two-search proof using certified nonvanishing of a central value and enumeration of rational triangles.

## Reproduction and licensing

The [verification guide](verification/README.md) describes the certificate replays, database comparisons and independent numerical checks. The [Lean package](lean/README.md) proves exact finite counts, square reduction, arithmetic consequences in the three residues and correctness of the numerical descent search under explicit hypotheses. The link between the squarefree criterion and triangles and the effective arithmetic inputs for general curves remain open in this formalization.

The original manuscript and software are provided under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for the verification tools. The [upstream audit](verification/upstream/README.md) checks pinned source files and their imports. The standalone Lean proofs do not import comparator challenges.
