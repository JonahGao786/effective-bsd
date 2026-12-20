# Finite certificates for Mordell–Weil rank and the congruent number problem

**MINGZE GAO** · [Research paper](paper/EffectiveBSD.pdf) · [LaTeX source](paper/EffectiveBSD.tex) · [Verification status](STATUS.md) · [Sources](references/README.md) · [DOIs and archived revisions](ARCHIVE.md)

This repository gives exact congruent-number tests and a way to certify Mordell–Weil rank by counting distinct rational classes. The eight-page manuscript states the algorithms, proofs and upstream inputs. Mathematical derivations, writing and software were assisted by OpenAI Codex.

## What was already known

OpenAI's [Family 386 rank preprint](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) already gives Tunnell's criterion in Corollary 16.7 and a terminating rank and basis algorithm over the rationals in Corollary 16.9. We use these announced results as cited inputs. We have not independently verified the preprints or replayed their full Lean proofs. The manuscript has not been peer reviewed.

## What the programs do

Python 3.10 or newer is sufficient. From the repository root, run

```sh
python -B -m algorithms.congruent 1 6 12 24 34 41 45 218
python -B -m algorithms.fibers 0 0 0 -36 0 --height 20
python -B -m algorithms.fibers 0 1 1 -2 0 --height 25
python -B -m unittest discover -s tests -v
```

* [congruent.py](algorithms/congruent.py) removes square factors and counts ordered, signed triples using integer square roots. For 34 it gives C = 4 and D = 8, hence yes. For 218 it gives C = 4 and D = 20, hence no. The equivalence with a triangle uses Tunnell and the cited rank equality.
* [fibers.py](algorithms/fibers.py) takes the five Weierstrass coefficients in order a1, a2, a3, a4, a6. It tests doubling fibers over the rationals and gives a rigorous **lower bound**. The two examples return at least 1 and at least 2. Use a double dash before coefficients that include negative fractions.
* [descent.py](algorithms/descent.py) implements the stopping rule on **supplied exact data**. Its tests use synthetic finite abelian groups. General Selmer computation and analytic enclosures in the paper are mathematical algorithms in this version. Neither is a Python backend here.

## Why the rank search stops

Write S(j) for the order of the Selmer group at p^j, with S(0) = 1. Let T count rational p-torsion points, including the origin. If c rational points represent distinct classes modulo p, stop once

```text
p · c · S(j−1) > T · S(j).
```

The ratio S(j)/S(j−1) is p to the rank times two nondecreasing torsion contributions expressed as indices. The strict inequality forces both indices to be one. Finiteness of the p-primary part of Sha guarantees eventual success. The successive orders and rational torsion counts also give the isomorphism type of this primary part. They provide no bound on the other primes.

For a Tunnell-free decision, apply the rank search to the curve with equation y² = x³ − n²x. The paper gives a separate two-search proof using certified nonvanishing of a central value and enumeration of rational triangles.

## Reproduction and licensing

The tests compare signed boxes with a truncated power series, check rational group laws and exercise the stopping inequality. See [the verification guide](verification/README.md). The original manuscript and software are provided under [Apache-2.0](LICENSE). Upstream articles, formalizations and third-party binaries are not redistributed in this release.
