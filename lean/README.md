# What Lean proves

The standalone project uses Lean 4.34.1 and [Mathlib d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). It has no dependency on the comparator challenges, the upstream Family 386 proofs or any new axiom.

## Finite arithmetic

* [Squarefree](EffectiveBSD/Squarefree.lean) finds the largest square divisor by a bounded search, proves the factorization, positivity, squarefreeness and preservation modulo eight when four does not divide the input.
* [Counts](EffectiveBSD/Counts.lean) bounds the first and third coordinates, uses a square root for the middle coordinate and accounts for each sign. It proves equality to the cardinality of the set of ordered signed integer triples for each of A, B, C, D, and proves `Primrec tunnellDecision`.
* [Residues](EffectiveBSD/Residues.lean) proves the mod-eight test, exact coefficient normalization and the sign convention for the finite theta sums. In particular `computable_tunnellDecision` and `tunnellDecision_eq_true_of_mod8` have **no geometric hypothesis**. They concern the Boolean coefficient test.
* [Triangles](EffectiveBSD/Triangles.lean) defines the positive-side rational triangle predicate, rules out zero and proves square scaling. The theorems `computable_congruent_of_criterion` and `congruent_of_mod8_of_criterion` take the **explicit hypothesis** `SquarefreeCriterion`. This is the as yet unproved-in-this-package equivalence of the finite test and the triangle predicate for positive squarefree inputs. Thus the proofs of the finite test and its computability do not constitute a full formal proof of congruent-number decidability.

## From triangles to central zeros

* [Torsion](EffectiveBSD/Torsion.lean) ports J. Cruz Cabrera's valuation proof for the family. [Curve](EffectiveBSD/Curve.lean) proves nonsingularity on positive inputs, checks positivity and exceptional points and proves `congruent_iff_rank` for Mathlib's actual rational point group and cardinal rank over the integers. [Witness](EffectiveBSD/Witness.lean) gives an independent primitive recursive witness check, `REPred CongruentNumber`, and a uniform decision theorem given a computable complete negative test.
* [The CM proof](A1/OAI.lean) constructs an entire function with the specified Euler product and a zero at 1 for each squarefree input in classes 5, 6 and 7. This central-zero theorem needs no rank premise. See [the mathematical derivation](../references/central-zero.md) and [the port and extension notes](A1/NOTICE.md).
* [Residue](Family386/Residue.lean) proves `congruent_of_mod8_of_lower` for all natural numbers with one of the three remainders. It uses only `OAI.NumberTheory.BSD.Lower` beyond the remainder hypothesis. It needs this inequality at order one. This is a theorem about the positive rational triangle predicate, independent of the signed-count criterion.
* [Rank](Family386/Rank.lean) uses the pinned `BSD.MainStatement` to identify the geometric predicate with a central zero. It also gives a path through the additional, explicit `TunnellVanishing` premise. [Semidecision](Family386/Semidecision.lean) reduces a different path to a computable test that eventually witnesses central nonvanishing on positive squarefree inputs in classes 1, 2 and 3. The Python interval method does not discharge that Lean hypothesis.
* The [two statement files](../verification/upstream/README.md) are pinned definitions. The [separate integration target](../verification/upstream/WithFamily.lean) requires an actual upstream build. The local package contains no proof of the rank inequality.

## Successive Selmer orders

[Stopping](EffectiveBSD/Stopping.lean) proves the arithmetic stopping implication for any base greater than one. Its function `Descent.hit` tests base two by natural multiplication, comparison, division and the integer logarithm. [Search](EffectiveBSD/Search.lean) proves this step primitive recursive, implements the unbounded search with `Nat.find`, and proves its result correct under `Descent.Models`. The separate uniform computability proof uses `Partrec.rfindOpt`. The input code does not contain a rank field.

The hypotheses of `Descent.computable_rank` are the cardinal bounds, power-of-two growth, eventual exhaustion and stabilization in `Models`, and uniform computability of rational 2-torsion counts, class counts and successive Selmer orders. The implementation here does not supply those hypotheses for arithmetic curves. The exact theorem statements are printed in [the audit](../verification/lean/audit.txt).

[Generation](EffectiveBSD/Generation.lean) proves the sumset argument for a set larger than half the quotient and the abstract descent using two height inequalities. The explicit quartic estimates and the Python basis and regulator routines are outside the Lean proof.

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

Supply another package directory if using an immutable shared cache. The script checks the package revisions, limits the search path to those libraries and a fresh output directory, and compiles the project from its source files. It checks the audit responses against the whitelist before exporting the proof dependency closure and replaying it in a new process. The optional `--imports` adds the full import replay. To retain the rebuild, use `--out` with a new directory. The ordinary Lake route and isolated build are alternative ways to compile the same local modules.

## External verification

Run the following from the repository root after producing the export in `lean/.lake/build/proofs` using the commands above. Install [lean4lean at 0048ed7](https://github.com/digama0/lean4lean/tree/0048ed71e784ecb5344de3c056cc415e8564f016) and build it **under 4.34.1**. The [4.37.0 Lean distribution](https://github.com/leanprover/lean4/releases/tag/v4.37.0) provides two pinned LeanExport sources, Nanoda and con-leche. The compiler used for the interchange code and all project proofs is 4.34.1.

```sh
python -B scripts/check_external.py --lean4lean /path/to/lean4lean --dist /path/to/lean-4.37.0
```

[Replay](Replay.lean) retains the declarations reachable from the targets of [Audit](Audit.lean) including proof bodies and mutual inductive families. It rejects unsafe and partial dependencies and unapproved axioms. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The exported object has no imports. The empty kernel replay checks the types of every retained declaration and equality of each selected proof expression.

[Complete](Complete.lean) regenerates the missing recursors in the kernel, checks the types and bodies of the original declarations and adds only those recursors. [Exchange](Exchange.lean) exports the result for the external checkers, parses it back and compares the declarations accounting for expression metadata and the let-expression optimization flag. [Inventory](Inventory.lean) counts the declaration groups. The verification script invokes lean4lean on the original export, Nanoda and con-leche on NDJSON and con-leche again on the completed object directly.

See [the checker record](../verification/lean/README.md). A proof checker verifies the formal statement, including all hypotheses. It does not validate the mathematical interpretation of an interface or the correctness of the Python programs.
