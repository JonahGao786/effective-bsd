# Replaying the proof of the residue theorem

The target is [`EffectiveBSD.congruent_of_mod8`](../upstream/ResidueA1.lean). The [expanded statement](../upstream/AuditA1.lean) requires positive rational sides, a right angle and area `n`. The sole hypothesis is `n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7`. The [source record](RESULTS.md) identifies the aggregate build and the underlying proofs.

## Results and their limits

The stock [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) checker ran `leanchecker --fresh -v A1Proof` from an empty environment. It [returned 0](records/replay.json) at 11:32:11 UTC on 20 December 2026 after 1,277.73 seconds. Its [one-line output](records/leanchecker.txt) identifies the target and mode. This check used a separate copy of the proof with the two unfolding hints described below. It used the unmodified checker executable.

[Lean4Lean](https://github.com/digama0/lean4lean/commit/0048ed71e784ecb5344de3c056cc415e8564f016) checked the original proof from an empty environment. The [transcript](records/lean4lean.txt) ends with `checked 438803 declarations`. The process returned 0 at 11:18:06 UTC on 20 December 2026, after 1,689.78 seconds. [Machine-readable records](records/replay.json) give the binary hashes, inputs and outputs. The inventory, dependency and axiom checks identify the statement to which this result applies.

A [logging version](ReplayTrace.lean) of Lean 4.34.1's [replay driver](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/Replay.lean) checked the same types and proof terms in the native kernel on a copy with two changed unfolding hints. It started with an empty environment and completed after 1,347.43 seconds at 11:23:32 UTC. It compared all original types and bodies against the resulting environment and identified 9,342 additional kernel-generated recursors. The [full log](records/replay-trace.txt.gz) lists visits before they are checked. Each row gives the monotonic clock reading in milliseconds, remaining names and the current declaration. The last line records successful completion of the comparisons.

The two native checks share the same kernel. [Lean4Lean's authors](https://github.com/digama0/lean4lean/blob/0048ed71e784ecb5344de3c056cc415e8564f016/README.md) describe its derivation from Lean's C++ kernel. The implementations can share defects.

[ProofEdges.lean](ProofEdges.lean) reads the proof bodies directly. Its [19 selected references](records/proof-edges.tsv) include the two direct inputs to the application. On one side, the central zero uses the three residue branches and a comparison of analytic specifications. On the other, the lower bound uses `independentPoints`, whose proof invokes `RADCOM.independent`. That proof in turn calls `EllipticRank.upper`. This list illustrates the proof structure. The replay checks the entire selected closure.

## Checking the statement against core Lean

[Target.lean](Target.lean) imports only `Init`. It specifies the desired statement directly in terms of natural and rational numbers. Neither the name of the project nor a reference to the upstream theorem appears in the definition.

```lean
def A1Expected : Prop :=
  ∀ {n : Nat}, n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 →
    ∃ a b c : Rat, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (n : Rat)
```

[CheckTarget.lean](CheckTarget.lean) takes the elaborated proposition from the compiled definition and checks all 1,932 declarations it uses transitively against the installed `Init`. The check then asks the kernel to verify two new declarations with this exact type in the original proof environment. One uses the exported theorem constant. The other uses the stored proof body directly. [Both succeeded](records/check-target.txt). Each starts from the same imported environment. This checks the meaning of the final statement and complements the separate replays of the dependency proofs from an empty environment.

## Inputs

The [proof archive](https://github.com/JonahGao786/effective-bsd/releases/download/v0.5.1/A1Proof-lean4.34.1-windows-x86_64.tar.zst) is a separate GitHub release asset. The source distribution includes [its manifest](records/proof-manifest.json). Use a trusted copy of the source and check the archive before extraction. Lean's native object format is specific to the toolchain and platform. Treat compiled modules as trusted inputs to the loader even when their declarations will be rechecked.

| Property | Value |
| --- | --- |
| Target | Windows x86-64, Lean 4.34.1, [`5045d005`](https://github.com/leanprover/lean4/commit/5045d0056413266e57c625dcd7c365b10e377c52) |
| Compressed bytes | 1,939,074,175 |
| Archive SHA-256 | `3c14ea810d5fc4e99f8e4ac038fb66aae4e8f4cfaea5401e318554897f38143a` |
| Original files | 14 proof parts and one theorem index |
| Unique declarations | 451,394, including 347,388 theorems |
| Standard axioms | `propext`, `Classical.choice`, `Quot.sound` |

[PackA1.lean](PackA1.lean) takes the compiled theorem out of the checked entry module and gives it a new import list. It compares the stored theorem with the original after saving the index. The index imports all 14 parts and contains just that theorem. Each part retains the digest in the [original range ledger](records/ranges.tsv). The [closure check](records/attached.txt) compared repeated declarations and traced the exact dependencies of the application. The [inventory](InventoryA1.lean) counts the unique names seen by the checkers.

The 14 rows of the ledger sum to 451,437 declaration records. The [comparison log](records/attached.txt) identifies 44 repeated theorem records with equal types and bodies. Counting the indexed application once gives 451,437 − 44 + 1 = 451,394 distinct names.

## Running the checks

Install the specified Lean distribution. Use Python 3.11 or later. The replay uses compiled proof data and does not require a local Mathlib build. From the root of the source checkout in PowerShell, place the archive one directory above it and run the following steps in order. Use a fresh extraction directory and a different output directory for each invocation.

```powershell
$archive = "../A1Proof-lean4.34.1-windows-x86_64.tar.zst"
$manifest = Get-Content -Raw verification/a1/records/proof-manifest.json | ConvertFrom-Json
if ((Get-FileHash -Algorithm SHA256 -LiteralPath $archive).Hash -ne $manifest.sha256) { throw "Archive mismatch" }
New-Item -ItemType Directory -Path ../extracted -ErrorAction Stop
tar -xf $archive -C ../extracted
if ($LASTEXITCODE -ne 0) { throw "Extraction failed" }
python verification/a1/verify_parts.py ../extracted/A1Proof --out ../inventory --inventory-only
```

To print the theorem, the lower bound and all three axiom reports directly from the extracted files, use [BundleAudit.lean](BundleAudit.lean). It starts with `prelude` and imports only `A1Proof`. The [output](records/bundle-axioms.txt) uses core syntax because the packaged declarations lack Mathlib's notation extensions.

```powershell
$oldLeanPath = $env:LEAN_PATH
$env:LEAN_PATH = (Resolve-Path ../extracted/A1Proof).Path
lean -j3 -s65536 verification/a1/BundleAudit.lean
if ($LASTEXITCODE -ne 0) { throw "Axiom audit failed" }
$env:LEAN_PATH = $oldLeanPath
```

For the native checker, use the following command. Pass `--prepare-only` to stop after checking the adjusted part.

```powershell
python verification/a1/verify_parts.py ../extracted/A1Proof --out ../native-run
```

For a separate check of the original proof files, build [Lean4Lean at `0048ed71`](https://github.com/digama0/lean4lean/commit/0048ed71e784ecb5344de3c056cc415e8564f016) using Lean 4.34.1. The checkout specifies 4.34.0, so the example explicitly selects the patch release. Adapt the executable path to the local installation.

```powershell
git clone https://github.com/digama0/lean4lean.git ../lean4lean
git -C ../lean4lean checkout --detach 0048ed71e784ecb5344de3c056cc415e8564f016
Push-Location ../lean4lean
elan run leanprover/lean4:v4.34.1 lake build lean4lean
Pop-Location
python verification/a1/verify_parts.py ../extracted/A1Proof --out ../second-run --lean4lean-only --lean4lean ../lean4lean/.lake/build/bin/lean4lean.exe
```

The [driver](verify_parts.py) checks the archive contents against the source manifest, checks the compiler revision, reads the inventory, performs both statement checks and runs the selected checker. It records the checker's output and requires a zero exit code. Keep sufficient memory available and run the commands sequentially.

## How the two inputs differ

The original proof uses two metric space projections marked `abbrev`. On this host, fresh replay with the native kernel and those original hints exhausted the available memory budget while checking `OAI.NumberTheory.RankCircuits.Config.Flavor.gear`. The expression compares two descriptions of the nonarchimedean absolute value on a completed field. A separate test isolated this behavior in the `ultra` field of the finite-place branch.

The native path uses [PrepareReplay.lean](PrepareReplay.lean). It changes only the following [unfolding hints](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/Declaration.lean) in a separate copy of part 0009.

| Definition | Original hint | Native copy |
| --- | --- | --- |
| `NormedField.toMetricSpace` | `abbrev` | `regular 1` |
| `MetricSpace.toPseudoMetricSpace` | `abbrev` | `regular 1` |

A hint helps the [kernel](https://github.com/leanprover/lean4/blob/v4.34.1/src/kernel/type_checker.cpp) choose which definitions to unfold in a definitional equality check. Both definitions and all their dependencies still have bodies. The program reads back the entire part, restores the two hints for comparison in memory and compares all 32,688 declarations with the source. Expression comparison uses Lean's equality up to binder names. The remaining 13 proof parts and the index are identical files. No extra axiom or theorem is inserted. The native command is `leanchecker --fresh -v A1Proof` on this separate set of files. The Lean4Lean command is `lean4lean --fresh A1Proof` on the original files.

The two checkers report counts differently. There are 11,314 constructors, 1,276 stored recursors and one additional member of a mutual inductive block. Grouping these with the corresponding inductives gives 451,394 − 11,314 − 1,276 − 1 = 438,803 declaration additions. Lean generates further recursors when checking inductive declarations. [CompleteA1.lean](CompleteA1.lean) can save just these additional recursors in a separate module for interchange with other checkers.

## Reproducing the diagnostic trace

The logging driver uses the same native kernel as the standard checker. Its source changes the namespace, adds progress output and wraps the replay in the comparison and recursor-saving code. The file has an added notice at the top. The [record check](check_replay.py) compares the rest of that source with the SHA-256 of the file compiled for the run. The program writes a new `A1Extra.olean` into the working directory. Run it in a new directory after preparing the native copy. The following example starts in the repository root.

```powershell
$src = (Resolve-Path verification/a1).Path
$oldLeanPath = $env:LEAN_PATH
$env:LEAN_PATH = (Resolve-Path ../native-run/native).Path
New-Item -ItemType Directory -Path ../diagnostic -ErrorAction Stop
Push-Location ../diagnostic
lean -j1 -s65536 -R "$src" -c ReplayTrace.c "$src/ReplayTrace.lean"
if ($LASTEXITCODE -ne 0) { throw "Lean compilation failed" }
leanc -leanshared -DLEAN_EXPORTING -O3 -o ReplayTrace.exe ReplayTrace.c "-Wl,--stack,134217728"
if ($LASTEXITCODE -ne 0) { throw "Linking failed" }
./ReplayTrace.exe
if ($LASTEXITCODE -ne 0) { throw "Replay failed" }
Pop-Location
$env:LEAN_PATH = $oldLeanPath
```

The separate [recursor driver](CompleteA1.lean) uses Lean's library replay function without progress logging. To inspect the dependency list alone, set `LEAN_PATH` to the original extracted `A1Proof` directory and run `lean --run verification/a1/ProofEdges.lean` from the repository root.

## Checking the compiled files directly with con-leche

For this route use the [optional recursor archive](https://github.com/JonahGao786/effective-bsd/releases/download/v0.5.1/A1Extra-lean4.34.1-windows-x86_64.zip) as well as the original `A1Proof` directory extracted above. Its [manifest](records/extra-manifest.json) fixes the ZIP and module digests. The ZIP contains one additional module with 9,342 kernel-generated recursors and no other declarations. Keep the two directories separate and on the same drive.

Use the Windows x86-64 `con-leche.exe` from [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0). The [Python driver](verify_direct.py) checks the file hashes, verifies the import graph, then asks the executable to check the declarations in all 16 modules. This route skips Lean elaboration, the Mathlib build and the large intermediate export. It takes the original unfolding hints.

```powershell
$extra = "../A1Extra-lean4.34.1-windows-x86_64.zip"
$info = Get-Content -Raw verification/a1/records/extra-manifest.json | ConvertFrom-Json
if ((Get-FileHash -Algorithm SHA256 -LiteralPath $extra).Hash -ne $info.sha256) { throw "Archive mismatch" }
Expand-Archive -LiteralPath $extra -DestinationPath ../extracted -ErrorAction Stop
python verification/a1/verify_direct.py ../extracted/A1Proof ../extracted/A1Extra --con-leche ../lean-4.37.0-windows/bin/con-leche.exe --jobs 1
```

The [direct check](records/con-leche-olean.txt) with one worker accepted all 438,803 grouped declarations in `--verified` mode. Its loader read 460,780 records including the 44 repeats, then checked blocks containing 460,736 distinct names. The first attempt with six workers hit the host's memory guard while loading. Use one worker on machines with limited memory.

The three main replay runs described at the start do not require the optional archive. For an independent reconstruction of the recursor file, follow the instructions for the diagnostic trace.

## Interchange with other checkers

The diagnostic replay above generated the 9,342 extra recursors needed to export complete inductive blocks. The extra module imports the theorem index and contains only these recursors. The [import graph](records/import-graph.txt) has 16 modules and 15 edges. The exchange program reads the new recursors together with the **original** proof objects. The two edited unfolding hints are absent from this input.

The resulting LeanExport 3.1.0 file contains 460,736 declarations. Its 438,803 grouped records include 347,388 theorems, 80,678 definitions, 115 opaque declarations, 10,615 inductive blocks, three axioms and four quotient primitives. The [reader](ExchangeA1.lean) decoded the file and [compared every declaration](records/round-trip.txt) against the input, including proof bodies and recursor rules. Expression comparison discards metadata, clears the `nonDep` flag on let expressions and uses Lean's expression equality up to binder names. It compares unfolding hints on definitions.

[con-leche](records/con-leche-json.txt) accepted the 438,803 grouped records of this file in `--verified` mode. Its log records two declarations moved earlier in the checking order and zero synthesized prelude records. [Nanoda](records/nanoda.txt) checked all 460,736 declarations with the permitted axioms restricted to `propext`, `Quot.sound` and `Classical.choice`. Both processes used 12 workers. See the [machine-readable record](records/interchange.json) for hashes, options and timings. The text transcripts normalize line endings and abbreviate the local export path to its file name.

The export has 8,969,241,942 bytes. Its SHA-256 is `85fae4fed0e4dbc4bf37b2e1809214c3129b1b9d2f79837d2c1f3c6effedaf52`. It can be regenerated locally. The [interchange script](interchange.py) compiles the [writer and reader](https://github.com/leanprover/lean4/tree/v4.37.0/src/LeanExport) with Lean 4.34.1, using the pinned sources and external checker executables from the Windows [Lean 4.37.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.37.0). Keep Lean 4.34.1 on the command path. Supply 4.37.0 as a directory argument. Use the same drive for the new output directory and the extracted objects. Run this after reproducing the diagnostic replay or pass `../extracted/A1Extra/A1Extra.olean` for `--extra` to use the optional download.

```powershell
python verification/a1/interchange.py ../extracted/A1Proof --extra ../diagnostic/A1Extra.olean --dist ../lean-4.37.0-windows --out ../interchange --jobs 12
```

The checking commands run sequentially. The recorded round trip peaked at approximately 17.5 GiB of private committed memory on the test system. Use `--build-only` to stop after compiling the exchange program.

## Scope

The original application and the proof of the rank lower bound are both included. The records concern the selected proof terms assembled from the [pinned sources](README.md). They do not certify that an ordinary Lake build of the unaggregated upstream checkout produces identical private names or identical files. The general decision procedure, arbitrary ranks and the other Family 386 developments have separate verification requirements.
