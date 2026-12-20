# Local proof record for version 0.3.0

These checks concern the [local Lean project](../../lean/README.md). It uses Lean 4.34.1, revision `5045d0056413266e57c625dcd7c365b10e377c52`, and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Scope

The [printed statements](audit.txt) include the actual cardinal rank, positive rational triangle predicate, minimal local factors, and Euler product. In particular, `congruent_curve_central_zero` has only the residue and squarefreeness premises. The following theorem is the geometric conclusion about all three residue classes.

```lean
EffectiveBSD.congruent_of_mod8_of_lower (lower : OAI.NumberTheory.BSD.Lower) {n : ℕ}
  (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : EffectiveBSD.CongruentNumber n
```

The explicit `lower` parameter remains. An axiom audit cannot discharge it. The two [pinned statement modules](../upstream/README.md) are part of the project. The optional integration file, comparator targets and the upstream rank and finiteness proofs are outside this check.

## Verification steps

| Check | Result |
| --- | --- |
| [Source rebuild](rebuild.txt) | 40 modules built in a new project directory from sources, with nine pinned dependency packages reused |
| [Axioms](audit.txt) | 86 theorem reports. One uses no axioms, the rest use subsets of `propext`, `Classical.choice`, `Quot.sound` |
| [Proof extraction](export.txt) | 73,827 declarations including 57,497 theorems, with zero imports |
| [Empty Lean kernel](check.txt) | All 73,827 types and all 86 selected proof terms matched |
| [Fresh replay](fresh.txt) | `leanchecker --fresh -v EffectiveBSDProof` passed on the entire selected closure |
| [Other checkers](external.txt) | lean4lean, Nanoda and con-leche on the exported proof data |

The source hashes and proof checks in the rebuild transcript come from the same isolated run. The fresh replay here uses the dependency closure reachable from the 86 targets, including all their proof dependencies. It does not imply replay of every unused declaration in every transitive Mathlib import. The optional `--imports` mode of the rebuild script requests that larger check separately.

The original import-free object has SHA-256 `865d0251d2ba702ac82396aea7ed71d3c689167a062af828bf1a8c83ba12c8ff` on this Windows build. It contains 1,229 constructors and 321 recursors, grouped with their inductives for 72,277 lean4lean checks. The kernel regenerated 792 additional recursors. The completed object has 74,619 declarations. Its NDJSON round trip checked names, types and proof bodies, with the metadata normalization described in [the reproduction instructions](../../lean/README.md). Nanoda counts 74,619 declarations, while con-leche counts 72,277 grouped records. The direct object check uses the completed Lean object without the interchange representation. Hashes and counts for the separate steps appear in [the transcript](external.txt). The release distributes sources to regenerate the objects. Exact binary hashes may vary by platform.

## Execution comparison

The [count comparison](comparison.txt) tests all 4,000 signed counts for 0 through 999 against independent integer boxes, and the 999 positive-input answers against Python. The comparison is retained from 0.2.0. The count modules and evaluation script are unchanged. To repeat, run `lake env lean Evaluate.lean > evaluation.txt` in the Lean directory, then `python -B -m scripts.check_lean_counts lean/evaluation.txt` at the repository root.
