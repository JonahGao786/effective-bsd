# What Lean proves

The standalone project uses Lean 4.34.1 and [Mathlib d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). It uses the [pinned Family 386 modules](../verification/upstream/bundled.tsv) for statements, local reduction, finite Kummer theory, modularity data and auxiliary results on Fourier expansions. Comparator challenges, the upstream rank and Sha finiteness proofs, and new axioms are excluded.

## Finite arithmetic

* [Squarefree](EffectiveBSD/Squarefree.lean) finds the largest square divisor by a bounded search, proves the factorization, positivity, squarefreeness and preservation modulo eight when four does not divide the input.
* [Counts](EffectiveBSD/Counts.lean) bounds the first and third coordinates, uses a square root for the middle coordinate and accounts for each sign. It proves equality to the cardinality of the set of ordered signed integer triples for each of A, B, C, D, and proves `Primrec tunnellDecision`.
* [Residues](EffectiveBSD/Residues.lean) proves the mod-eight test, exact coefficient normalization and the sign convention for the finite theta sums. In particular `computable_tunnellDecision` and `tunnellDecision_eq_true_of_mod8` have **no geometric hypothesis**. They concern the Boolean coefficient test.
* [Triangles](EffectiveBSD/Triangles.lean) defines the positive-side rational triangle predicate, rules out zero and proves square scaling. The theorems `computable_congruent_of_criterion` and `congruent_of_mod8_of_criterion` take the **explicit hypothesis** `SquarefreeCriterion`. This is the as yet unproved-in-this-package equivalence of the finite test and the triangle predicate for positive squarefree inputs. Thus the proofs of the finite test and its computability do not constitute a full formal proof of congruent-number decidability.

## From triangles to central zeros

* [Torsion](EffectiveBSD/Torsion.lean) ports J. Cruz Cabrera's valuation proof for the family. [Curve](EffectiveBSD/Curve.lean) proves nonsingularity on positive inputs, checks positivity and exceptional points and proves `congruent_iff_rank` for Mathlib's actual rational point group and cardinal rank over the integers. [Witness](EffectiveBSD/Witness.lean) gives an independent primitive recursive witness check, `REPred CongruentNumber`, and a uniform decision theorem given a computable complete negative test.
* [The CM proof](A1/OAI.lean) constructs an entire function with the specified Euler product and a zero at 1 for each squarefree input in classes 5, 6 and 7. This central-zero theorem needs no rank premise. See [the mathematical derivation](../references/central-zero.md) and [the port and extension notes](A1/NOTICE.md).
* [Residue](Family386/Residue.lean) proves `congruent_of_mod8_of_lower` for all natural numbers with one of the three remainders. It uses only `OAI.NumberTheory.BSD.Lower` beyond the remainder hypothesis. It needs this inequality at order one. This is a theorem about the positive rational triangle predicate, independent of the signed-count criterion.
* [Rank](Family386/Rank.lean) uses the pinned `BSD.MainStatement` to identify the geometric predicate with a central zero. It also gives a path through the additional, explicit `TunnellVanishing` premise. [Semidecision](Family386/Semidecision.lean) reduces a different path to a computable test that eventually witnesses central nonvanishing on positive squarefree inputs in classes 1, 2 and 3. The Gaussian method below supplies this test in Lean.
* The [two statement files](../verification/upstream/README.md) are pinned definitions. The [separate integration target](../verification/upstream/WithFamily.lean) requires an actual upstream build. The local package contains no proof of the rank inequality.

## From a central value to a decision procedure

[Decide](A3/Decide.lean) proves `computable_congruent_direct_of_bsd`. Its type is `BSD.MainStatement → ComputablePred CongruentNumber`. Alternatively `computable_congruent_of_central_criterion` needs only an entire continuation with the required Euler product and the central vanishing criterion on each positive squarefree input. Zero is handled separately.

* [Transfer](A3/Transfer.lean) identifies the central value for every such continuation. [Integral](A3/Integral.lean) evaluates the split Mellin integral. [EffectiveLattice](A3/EffectiveLattice.lean) obtains a uniform algorithm for the finite-character Gaussian formula, while [Tail](A3/Tail.lean) proves the sharper analytic cutoff bound.
* [Center](A3/Center.lean) proves `central_enclosures` and `semidecision`. The single computable family produces rational complex approximants and eventually detects nonvanishing. The positive search enumerates exact rational witnesses. A second decision proof uses the known class-specific central zeros. See the [mathematical argument](../references/computability.md).
## Executing the Lean algorithm

The [interpreter loop](Executable/Loop.lean) and [decision theorem](Executable/Decide.lean) give a second construction. `EffectiveBSD.Executable.solve` has type `ℕ → Option Bool` and takes no proof input. It inspects finite stages in order. The least fixed point is defined using Lean's `partial_fixpoint`. Its logical definition and the proof of a finite hit are part of the checked development.

* `positive_iff` characterizes the parameter search for rational triangles. `enclosure_err` proves the rational disk bound and `test_iff` gives the nonvanishing test for the specified central value on squarefree inputs. These three results need no rank premise.
* `stage_terminates` proves existence of a hit under `BSD.MainStatement`. Under the same premise `solve_eq` identifies the loop with `some (checked bsd n)`. Theorems `solve_iff` and `solve_false_iff` characterize both outcomes. The zero input returns false. The [proof of the disk arithmetic](../references/executable.md) also explains the distinction between this construction and the Turing theorem.

After building the library, run [DecideCLI](DecideCLI.lean) in this directory.

```sh
lake env lean --run DecideCLI.lean solve 0 5 6 7 13 20 34 41 1 2
lake env lean --run DecideCLI.lean stage 5 0
lake env lean --run DecideCLI.lean disk 1 3 16
```

The last command takes a squarefree input, a lattice cutoff and a precision index. It prints the rational real and imaginary coordinates, radius and a Boolean indicating exclusion of zero. The wrapper handles parsing and printing outside the proof. The [executable Python search](../algorithms/triangle_search.py) has a separate [rounding and termination proof](../references/lattice.md).

From the repository root, `python -B -m scripts.check_solver` compares the three commands with signed counts and a separate central-value enclosure. The [check script](../scripts/check_solver.py) accepts `--packages` and `--objects` to choose a read-only package cache and a source rebuild's `.lake/build/lib/lean`.

## Point classes, Euler products and rank

[RationalPoints](EffectiveBSD/RationalPoints/PointChecks.lean) works with five triples of naturals representing arbitrary rational coefficients. The decoder covers all rational long models. The [point algorithms](../references/point-codes.md) check the group law, produce a surjective enumeration, and decide whether the difference of two points has a half. They count rational two-torsion including infinity. The actual finite point tests are primitive recursive on the codes.

[GoodEuler](EffectiveBSD/GoodEuler/FormalProduct.lean) computes the signed coefficients of the [formal Euler product](../references/coefficients.md) after omitting primes dividing the discriminant of a specified integral equation. This includes a proof of the comparison with the minimal-model factors at the retained primes, including in residue characteristics two and three.

[Stopping](EffectiveBSD/Stopping.lean) and [Search](EffectiveBSD/Search.lean) prove termination and computability under the numerical hypotheses of `Descent.Models`. [Kummer](EffectiveBSD/Kummer/Kummer.lean) identifies the orders from the actual abelian-variety Kummer maps. [PrimeSearch](EffectiveBSD/Kummer/PrimeSearch.lean) combines point classes with the successive orders. A computable choice of prime may vary with the model. See [the complete statement of the inputs and proof](../references/kummer.md).

The main rational result [computable_code_rank](EffectiveBSD/Small/General.lean) uses exactly the pinned statements `BSD.MainStatement` and `OAI.NumberTheory.RankCircuits.XL.Modularity`. The [rank guide](../references/rank-lean.md) gives the map through [level divisibility](EffectiveBSD/Level/SharpAssembly.lean), [analytic correction](EffectiveBSD/GoodEuler/FiniteCorrection.lean), [Mellin order](EffectiveBSD/Mellin/GoodEuler.lean), [uniform moment approximation](EffectiveBSD/B3/Moments.lean) and [the final search](EffectiveBSD/Small/Rank.lean). It proves Mathlib `Computable`, an existence statement about an algorithm on codes.

[Small.Angles](EffectiveBSD/Small/Angles.lean) uses the same two inputs to obtain a decision procedure and computable rational witnesses. The geometry and the [complete torsion algorithm](EffectiveBSD/RationalPoints/TorsionEnumeration.lean) are independent of the analytic premises. [ImShin](EffectiveBSD/Angles/ImShin.lean) proves the rank criterion for each of the four angles. [Wide](EffectiveBSD/Angles/Wide.lean) extends the elementary doubling argument to an infinite family. No theta series identity from the four-angle paper is used here.

For rational elliptic curves the earlier [rank specializations](EffectiveBSD/Kummer/RationalRank.lean) return `Computable codeRank`. The function agrees with the rank of the Mathlib point group on every nonsingular code. Singular codes are repaired using the model $y^2=x^3-x$.

* `computable_code_rank_of_windows` requires BSD and a uniform provider of valid completed derivative intervals. [AffineGeneration](EffectiveBSD/Kummer/AffineGeneration.lean) derives finite generation from the rank bound and Mathlib height descent. No height computation is needed in the point search.
* `computable_code_rank_of_selmer` requires `SAV.MW`, `SAV.ShaFinite`, an additive comparison with the abelian-variety points and a uniform algorithm for dyadic Selmer orders. The formal Kummer exactness result supplies the finite cardinal identities. A proof of finiteness alone would not supply their computability.

[Generation](EffectiveBSD/Generation.lean) proves the sumset argument for a set larger than half the quotient and the abstract descent using two height inequalities. [LongQuartics](EffectiveBSD/RationalPoints/LongQuartics.lean) and [TorsionHeight](EffectiveBSD/RationalPoints/TorsionHeight.lean) give the duplication bound used for torsion. The full height argument for a generating set, the basis and the regulator routines remain outside this formalization.

## Reproduction

For a standard checkout, from this directory with the selected toolchain available, use

```sh
lake exe cache get
lake build EffectiveBSD
lake env lean -j1 Audit.lean
lake env lean -j1 -s65536 --run Replay.lean export
lake env lean -j1 -s65536 --run Replay.lean check
lake env leanchecker --fresh -v EffectiveBSD
```

Preserve the versions in [the manifest](lake-manifest.json). The isolated source build used in verification bypasses Lake once the packages are available. From the repository root with the 4.34.1 toolchain on PATH run

```sh
python -B scripts/rebuild_lean.py --packages lean/.lake/packages --imports
```

Supply another package directory if using an immutable shared cache. The script checks the package revisions, limits the search path to those libraries and a fresh output directory, and compiles the project from its source files. The script permits only the known upstream style and deprecation diagnostics at their pinned locations. It checks the audit responses against the whitelist before exporting the proof dependency closure and replaying it in a new process. The optional `--imports` adds the full import replay. To retain the rebuild, use `--out` with a new directory. The ordinary Lake route and isolated build are alternative ways to compile the same local modules.

## External verification

Run the following from the repository root after producing the export in `lean/.lake/build/proofs` using the commands above. Install [lean4lean at 0048ed7](https://github.com/digama0/lean4lean/tree/0048ed71e784ecb5344de3c056cc415e8564f016) and build it **under 4.34.1**. The [4.37.0 Lean distribution](https://github.com/leanprover/lean4/releases/tag/v4.37.0) provides two pinned LeanExport sources, Nanoda and con-leche. The compiler used for the interchange code and all project proofs is 4.34.1.

```sh
python -B scripts/check_external.py --lean4lean /path/to/lean4lean --dist /path/to/lean-4.37.0
```

[Replay](Replay.lean) retains the declarations reachable from the targets of [Audit](Audit.lean) including proof bodies and mutual inductive families. It rejects unsafe and partial dependencies and unapproved axioms. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The exported object has no imports. The empty kernel replay checks the types of every retained declaration and equality of each selected proof expression.

[Complete](Complete.lean) regenerates the missing recursors in the kernel, checks the types and bodies of the original declarations and adds only those recursors. [Exchange](Exchange.lean) exports the result for the external checkers, parses it back and compares the declarations accounting for expression metadata and the let-expression optimization flag. [Inventory](Inventory.lean) counts the declaration groups. The verification script invokes lean4lean on the original export, Nanoda and con-leche on NDJSON and con-leche again on the completed object directly.

See [the checker record](../verification/lean/README.md). A proof checker verifies the formal statement, including all hypotheses. It does not validate the mathematical interpretation of an interface or the correctness of the Python programs.
