# An end-to-end check of the residue theorem

The target is [`EffectiveBSD.congruent_of_mod8`](../upstream/ResidueA1.lean). Its only premise about the natural number is that its residue modulo eight is 5, 6 or 7. The conclusion asks for positive rational sides of a right triangle of area exactly that number. The [audit file](../upstream/AuditA1.lean) spells out the entire conclusion independently of the name `CongruentNumber`.

The [application](../../lean/Family386/Residue.lean) first proves the implication from `OAI.NumberTheory.BSD.Lower`. Its analytic input comes from [the Euler-product calculation](../../lean/A1/OAI.lean). The [two-import entry](../upstream/ResidueA1.lean) applies that implication to [the upstream proof](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD.lean) of the lower bound. The upstream proof itself uses upper-bound machinery. This check has one application as its target. The uniform decision procedure and general rank algorithms remain outside its scope.

## Inspect the evidence

See the [results](RESULTS.md) for the commands that actually ran and their outcomes. The [note](../../paper/ResidueA1.pdf) gives the mathematics. The three small checks below require Python 3.11 or later. Run them from the repository root.

```sh
python verification/a1/check_note.py
python verification/a1/check_sources.py
python verification/a1/check_audit.py verification/a1/records/audit.txt
```

The first check evaluates the finite transforms and example by exact arithmetic. The second checks the local source files against the ledger. The third reads the recorded Lean transcript. These quick checks do not themselves verify a proof.

## Rebuild from the pinned sources

Use Lean 4.34.1 with Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. A full ordinary build can be very large. The following is a separate route for machines with enough memory and disk space. It avoids aggregation. Use Git with LF line endings and a new output directory.

```sh
git clone --filter=blob:none --no-checkout https://github.com/openai/math.git ../openai-math
git -C ../openai-math -c core.autocrlf=false checkout --detach 25d68c071b4859f800ddbe07a3d51f37830104d2
python verification/a1/check_sources.py --upstream ../openai-math
python verification/a1/verify.py --upstream ../openai-math --out ../a1-run --extract
```

The script requests the Lake targets `Family386.Residue` locally and `OAI.NumberTheory.BSD` upstream. The upstream module search path takes precedence for the two shared statements. The script compares their bytes before building. Pass `--use-built` to reuse trusted local builds at those pins. Without `--extract`, it stops after checking the two Lean files, their expanded example and the axiom reports. With that option it also extracts the declaration closure, checks it, replays it from an empty kernel and invokes `leanchecker --fresh`. Different layouts can produce different private names and archive digests.

## How the recorded build worked

The local application and its 32 dependencies were taken from a clean build of the unchanged files listed in [local.tsv](records/local.tsv). Two are shared statement modules. The separate upstream build used the fixed Git tree in [inventory.json](records/inventory.json). The [module ledger](records/modules.tsv) gives Git blob names, SHA-256 digests, order and output modules. The [object ledger](records/objects.tsv) lists the 4,748 checked products. [Raw text hits](records/flags.tsv) include comments and unrelated declarations. They are a discovery aid only.

The build processed 14,602 upstream source modules, using 1,119 aggregate units and 68 individual modules. Aggregation changes visibility and private names. It can introduce extra notation, instances and simp rules. The Lean drivers narrow these scopes, resolve ambiguous names, qualify private helpers and occasionally supply implicit arguments explicitly in the parsed syntax. The original source bytes were checked against Git. The recorded run differs from a conventional one-file-per-module Lake build. The release asset `A1-batch-records.zip` contains the successful prefix lists, import lists, normalized logs, scope tables and driver sources for inspection. Some early runs lack a recorded driver label. Failed suffixes did not count toward coverage. Recompiled unit `t00264` supersedes an earlier unit with unwanted instance parameters. Three receipts were recovered from the corresponding logs and products after a scheduler interruption.

[The proof reader](A1Slices.lean) walks the compiled module graph in reverse dependency order. It reads private bodies in split modules. It starts with the local implication and the upstream lower bound and adds dependencies from both types and bodies, including mutual inductive blocks. Repeated generated theorems must agree, including proofs. Every selected name must be reachable and every dependency present.

For memory control, the Lean entry point sees the selected declarations through two import-only modules and the ordinary notation base. These modules have no declarations of their own. The entry and audit sources are byte-identical to those in this repository. The reader takes the resulting theorem from Lean's output and checks its exact type and application of the lower bound. It rejects unexpected axioms, unsafe or partial declarations and the native-decision escape constants. It compares the allowed axioms and quotient primitives with the toolchain's Init files. A closed dependency set and a three-axiom report are necessary checks. Kernel replay additionally checks the proof terms.

## Attribution

MINGZE GAO\
Mathematical proof and Lean formalization by GPT-6.3 Astra in Codex

See [NOTICE](../../NOTICE) and the [source mapping](../../lean/A1/NOTICE.md) for the prior work, licenses and scope of the adaptation.
