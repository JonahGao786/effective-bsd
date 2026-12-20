# CM central-value formalization

This directory incorporates Lean source from [Deicyde/diophantine-z-q, commit 498e451f0c602c018d511593813d702197048412](https://github.com/Deicyde/diophantine-z-q/tree/498e451f0c602c018d511593813d702197048412), distributed under the [Apache License 2.0](../../LICENSE). The upstream project is Jack McCarthy’s fork of Elliot Glazer’s project. See the [upstream contributor record](https://github.com/Deicyde/diophantine-z-q/blob/498e451f0c602c018d511593813d702197048412/CONTRIBUTORS.md) for author and AI-assistance credits.

All source paths below are relative to the pinned upstream `ZInQKernel/` directory.

| Local files relative to `A1/` | Upstream source and modifications |
| --- | --- |
| `Gauss.lean` | `Contrib/GaussFE/Gauss.lean`, with unused section parameters removed |
| `Local.lean` | Selections from `Model/Field/ShortWeierstrass.lean` and `RouteK/Rank/LFunctionCd.lean` with narrower imports |
| `Continuation.lean` | Selected analytic definitions and lemmas from `Hypotheses/CR3Literature.lean` |
| `EvenLocal.lean`, `Twist.lean` | Selected statements and proofs from `Contrib/HeckeAll/LocalCd.lean` and `Contrib/HeckeAll/Continuation.lean` |
| `Theta.lean`, `Dual.lean`, `Euler.lean`, `Fourier.lean`, `GaussQuadratic.lean`, `GaussPrime.lean`, `Recurrence.lean`, `Multiplicative.lean`, `Hecke.lean` | `Contrib/HeckeFE/Basic.lean`, divided into smaller compilation units with narrower imports. Unused links to other parts of the upstream project and unused section parameters are omitted. |
| `GaussLink.lean` | The class 5 functional-equation result from `Contrib/GaussFE/FunctionalEquation5.lean` |
| `Eigen.lean`, `FourierThree.lean`, `Summable.lean` | Extensions of the analytic continuation, finite Fourier transform, and lattice-series proofs of `Contrib/HeckeFE/Basic.lean` |
| `Padic.lean` | Adaptation of `RouteK/Rank/LFunctionCd.lean` and `Contrib/HeckeAll/LocalCd.lean` to the standard rings of p-adic integers |
| `Weights.lean`, `Central.lean`, `Evaluation.lean`, `OAI.lean` | Additional character calculations, central vanishing, summation of prime-power series, and identification with the OpenAI Euler-product definition |

The comparison in [A3/Transfer.lean](../A3/Transfer.lean) also adapts the positive-half-plane identity theorem in `Contrib/HeckeFE/Basic.lean`. It keeps the full central value through the change of scale and analytic continuation.

The port uses Lean 4.34.1. Upstream used Lean 4.35.0. Local extensions cover the residue classes 6 and 7 modulo 8 and identify the resulting CM Dirichlet series with the prime-indexed Euler product in [OpenAI’s elliptic rank statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/EllipticRank/Statement.lean). The central-value result does not import BSD, Sha finiteness, a modularity theorem, or any comparator file.
