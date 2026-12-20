# Local proof record for version 0.4.0

The [source project](../../lean/README.md) uses Lean 4.34.1, revision `5045d0056413266e57c625dcd7c365b10e377c52`, and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## What was proved

The [printed statements](audit.txt) include the actual rational triangle predicate, cardinal rank, minimal local factors and Euler product. In particular, the following three results connect computability, termination and correctness.

```lean
EffectiveBSD.computable_congruent_direct_of_bsd (bsd : OAI.NumberTheory.BSD.MainStatement) :
  ComputablePred CongruentNumber

EffectiveBSD.Executable.solve_eq (bsd : OAI.NumberTheory.BSD.MainStatement) (n : ℕ) :
  Executable.solve n = some (Executable.checked bsd n)

EffectiveBSD.Executable.solve_iff (bsd : OAI.NumberTheory.BSD.MainStatement) (n : ℕ) :
  Executable.solve n = some true ↔ CongruentNumber n
```

The first result is a statement in Mathlib's theory of recursive functions. The independent program `solve : ℕ → Option Bool` takes no proof argument. Lean defines the unbounded search by `partial_fixpoint` with least-fixed-point semantics. The equation `solve_eq` proves that it returns a Boolean on every input under the displayed premise. The two correctness theorems characterize both outputs. The residue-class theorem `congruent_of_mod8_of_lower` still needs just the lower rank inequality. The central zero theorem for the squarefree residue classes needs neither inequality.

An axiom report cannot discharge an explicit theorem argument. The [21 pinned modules](../upstream/README.md) include statements and parts of the upstream descent development. The upstream rank and finiteness proofs, comparator targets and optional integration files lie outside this replay. The rank algorithms in this version require additional effective inputs.

## Verification steps

| Check | Result |
| --- | --- |
| [Source rebuild](rebuild.txt) | 127 modules in a new project directory using nine pinned dependency packages |
| [Axioms](audit.txt) | 219 reports. One uses no axioms, the rest use subsets of `propext`, `Classical.choice` and `Quot.sound` |
| [Proof extraction](export.txt) | 107,009 declarations including 82,926 theorems, with zero imports |
| [Empty Lean kernel](check.txt) | All 107,009 types and all 219 selected proof terms matched |
| [Fresh replay](fresh.txt) | `leanchecker --fresh -v EffectiveBSDProof` passed on the selected closure |
| [Other checkers](external.txt) | lean4lean, Nanoda and con-leche on exported proof data |
| [Interpreter](solver.txt) | 18 inputs, one individual search stage and one interval comparison |

The transcript joins the successful compilation steps in dependency order. During the isolated build we reviewed warnings in the pinned sources and corrected one numerical example in `Audit.lean` by first applying `Nat.unpair_pair`. On resumption we matched source hashes against the transcript and checked for the corresponding compiled modules in that build directory. The 13 style suggestions about local instances and one deprecation of `if_pos` come from unchanged upstream files. The rebuild script checks those diagnostics by location and fails on other source warnings.

The closure includes all proof dependencies of the 219 selected targets. The optional `--imports` mode of the rebuild script requests a larger check including unused declarations in transitive imports. The release distributes sources to regenerate the objects. Binary hashes can vary by platform.

## Proof objects

The import-free object on this Windows build has SHA-256 `f3a5567e07ac84a5341e1335f5fd551551491e6aaafd49a72769cf95381324ea`. Grouping its 1,785 constructors and 492 recursors with their inductives gives 104,732 lean4lean checks. The Lean kernel regenerated 1,115 additional recursors. The resulting 108,124 declarations include 82,926 theorems. The [exchange record](external.txt) gives separate hashes for the original object, the completed object and the NDJSON stream. The graph and direct-object checks resumed from the completed interchange check after a resource scheduling pause. The three data hashes and the con-leche executable hash were verified before and after those checks. See the [reproduction instructions](../../lean/README.md) for metadata normalization. Nanoda counts individual declarations. Con-leche counts grouped records both in the stream and in its independent reading of the completed object.

## Execution comparisons

The [decision program run](solver.txt) uses the modules built in the isolated directory. On the 17 positive inputs its answers agreed with an independent signed enumeration. At zero it returned false. For input 5 the first stage succeeded. For the squarefree kernel 1 the endpoints of an independently computed 32-bit interval both lie in the tested Lean disk. The wrapper, compiler and interpreter are used for execution. The mathematical proofs concern the definitions inside Lean.

The [count comparison](comparison.txt) tests all 4,000 signed counts for 0 through 999 against independent integer boxes, and the 999 positive-input answers against Python. The comparison is retained from 0.2.0. The count modules and evaluation script are unchanged. To repeat, run `lake env lean Evaluate.lean > evaluation.txt` in the Lean directory, then `python -B -m scripts.check_lean_counts lean/evaluation.txt` at the repository root.
