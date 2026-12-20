# A1 source record · version 0.5.0

**Theorem.** If a natural number has residue 5, 6 or 7 modulo 8, it is the area of a right triangle with positive rational sides. The [Lean entry](../upstream/ResidueA1.lean) has no rank assumption. Lean also checked [an explicit formulation](../upstream/AuditA1.lean) with the three rational witnesses, positivity, the Pythagorean equation and the area equation.

This record reports the checks at the [version 0.5.0 source release](https://github.com/JonahGao786/effective-bsd/releases/tag/v0.5.0). See the [subsequent proof replays](REPLAY.md) for checks performed after that release. The [guide](README.md) gives the method and reproduction commands. The [mathematical note](../../paper/ResidueA1.pdf) gives the proof and attribution.

| Check | Recorded result |
| --- | --- |
| Inputs | Lean 4.34.1, Mathlib `d13f23b7`, [openai/math `25d68c07`](https://github.com/openai/math/commit/25d68c071b4859f800ddbe07a3d51f37830104d2). Checked 33 local source files and 14,602 upstream modules against the [source ledgers](records/). |
| Upstream elaboration | All 14,602 modules covered, including the module defining `rankLowerBound`. Aggregate compilation with scope corrections and reused products. [Inventory](records/inventory.json). |
| Proof inputs | The [joint closure](records/check.txt) contains the local implication and a proof of `Lower`, including `independentPoints` and `RADCOM.independent`. 451,393 declarations before the application. |
| Lean entry and expanded example | Both [invocations succeeded](records/entry-run.txt) on the selected proof bodies. [Printed statements and proof](records/audit.txt). |
| Axioms | Each of the lower bound, the local implication and the final theorem uses exactly `propext`, `Classical.choice`, `Quot.sound`. |
| Final proof object | [Checked](records/attached.txt) the type, application of the lower bound and exact closure of `EffectiveBSD.congruent_of_mod8`. 451,394 declarations including 347,388 theorems. No additional axioms, unsafe or partial declarations, `sorryAx` or native decision constants were found in the selected closure. |
| Finite calculations in the note | [Exact checks](check_note.py) cover the two transforms modulo four and the triangle of area 45. |

The [range ledger](records/ranges.tsv) identifies the 14 pieces of the selected proof and the number of unresolved names after each step. The final count is zero. [Module contributions](records/selected.tsv) precede deduplication. The reader checked equality of 44 repeated generated theorems across the parts. The [result file](records/result.json) gives the source and local artifact digests. Log paths in this directory have been shortened.

## Verification boundary

Version 0.5.0 recorded source elaboration, the axiom reports and dependency checks. At that date the combined proof had yet to complete a fresh kernel replay. The attempt to pack all the selected declarations into a single file reached the host memory limit after the declaration checks. The separate check of the final application uses the original 14 parts. The single-file artifact is excluded. The [later replay record](REPLAY.md) uses those same 14 parts and a small index.

The local and upstream proofs were joined by retaining the selected compiled declarations and reading them through import-only modules. This differs from a normal build with the full upstream search path. An ordinary full Lake build of all upstream modules is outside this record. Axiom inspection does not replace kernel replay. The [previous replay results](../lean/README.md) apply to the version 0.4 standalone package.

This release covers the three residue classes. The general solver, rank algorithms and the rest of the two Family 386 manuscripts have separate verification requirements. The mathematical result uses prior work identified in the note and carries no claim of priority or peer review.
