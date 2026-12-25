# Family 386 source audit

The [pinned merge](https://github.com/openai/math/commit/25d68c071b4859f800ddbe07a3d51f37830104d2) has Git committer time 2026-12-20 01:19:35 UTC. The [release history](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/history.md) calls this the December 19 release. Its [scope statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) separates the rank identity over ℚ from the stronger function-field results. The symmetric-power extension of elliptic RH lies outside the stated Lean scope.

This audit checks pinned source bytes, import headers and selected declarations. It cannot certify proof terms or axiom dependencies. The comparator JSON files specify which axioms a verification would permit. They give no evidence that a particular check has passed.

## Reproduction

Run the following commands from the repository root with Python 3.10 or later, Git with partial-clone support and Lean 4.34.1. Use `--lean` with an absolute executable path if the default Lean version differs.

```sh
python scripts/inspect_upstream.py --interfaces --fetch
python scripts/inspect_upstream.py --fetch
```

The first command fetches the small interface subset and the second checks the full selected import closure. Omit `--fetch` for offline checks after the sources have been fetched. The default work directory is `.work/upstream/`. The script writes downloaded blobs below `source/` and stores the full header graphs alongside that directory. It compares the JSON summaries with the reference records here. There are no prebuilt Lean objects in the release. The standalone project includes 83 original modules under `lean/OAI`. They supply the rank statements, abelian-variety interfaces and Kummer maps, local reduction, modularity definitions, arithmetic of expansions at cusps and selected auxiliary theorems. The [bundled source inventory](bundled.tsv) records Git blob IDs and SHA-256 digests of their 736,875 bytes. Verify it locally with `python scripts/check_pins.py`. With the full Git checkout, add `--checkout /path/to/openai-math` to compare the bytes directly with the objects at the pin. The alternative `--source` accepts extracted sources containing the corresponding paths under `lean/OAI`.

The `modules.txt` and `interfaces.txt` indexes enumerate modules, with a trailing `.*` denoting all descendants of a namespace. The script validates the Git tree and blob identifiers. The independent content digest is SHA-256 over the concatenation, in ascending module-name order, of each UTF-8 repository-relative path, one NUL byte and the 32-byte SHA-256 of its content. `ParseHeaders.lean` calls Lean's `parseImports'` on the source text. For every selected root, the script follows all OAI imports including private and meta imports. It rejects missing OAI dependencies and imports outside OAI, Mathlib, Init, Lean and Std. It also checks that the union equals the entire index. Counts exclude the internals of external libraries. An import closure is larger than the transitive proof dependencies of an individual declaration in general.

| Module below `OAI.NumberTheory` | OAI modules including root | Role |
| --- | ---: | --- |
| `BSD.WeakBSD` | 14,694 | Comparator solution for rank |
| `BSD` | 14,602 | Entire-function rank equality |
| `BSD.Statement` | 2 | Statement only |
| `ShaFiniteness.Comparator` | 4,946 | Comparator solution for elliptic curves |
| `ShaAV.Comparator` | 5,493 | Comparator solution for abelian varieties |
| `ShaAV` | 5,510 | Includes the Selmer corank theorem |
| `ShaAV.Selmer.Finite` | 12 | Finite-level Kummer theory |
| `ShaAV.Pow.Points` | 6 | Multiplication on geometric points |

The union contains 16,461 OAI sources totaling 87,503,305 bytes. The small subset includes 23 OAI sources totaling 97,929 bytes. The raw word counters in the reports include comments. For instance, the occurrence of `unsafe` is in a comment about an estimate in `HeckeWeil/Flats/Speed/Assemble/Report.lean`. Neither an empty match count nor source inspection replaces `#print axioms` or independent kernel replay.

## Where the mathematical statements live

All paths below are under [the pinned OAI number theory directory](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory). Each corresponding target under `lean/ComparatorChallenges/` ends in a placeholder proof. These target files are never imported. The solution modules are listed in [formalization.yaml](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/formalization.yaml) and in the three comparator JSON files.

### Rank and central values

* [BSD/WeakBSD.lean, lines 50–104](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean#L50-L104) proves `WeierstrassCurve.Affine.Rat.weakBSD` for `E : Affine ℚ` with `[E.IsElliptic]`. It uses `OAI.NumberTheory.BSD.RADCOM.main` and identifies the Euler product with Mathlib's L-series on the open half-plane Re(s) > 3/2. The comparator conclusion uses meromorphic order and integer-module finrank.
* [BSD.lean, lines 19–32](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD.lean#L19-L32) exposes `OAI.NumberTheory.BSD.main` with an explicit ellipticity argument. Its [statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/Statement.lean#L16-L24) gives a unique entire L-function and a natural number whose casts are the analytic order at one in ℕ∞ and the point rank in `Cardinal.{0}`. This formulation is preferable for a central-value argument. Meromorphic order alone does not specify the value assigned at an isolated point.
* [EllipticRank/Statement.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/EllipticRank/Statement.lean#L20-L39) uses `Module.rank ℤ E.toAffine.Point`, with the point at infinity included. It requires complex differentiability and the Euler product with Mathlib's local polynomials at every prime. [BSD/RADCOM.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/RADCOM.lean#L11-L27) also gives an existential family of points independent modulo torsion.
* The theorem [EllipticRank.arithmetic](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/EllipticRank/Main.lean#L15-L23) includes [RankCircuits.HW.EllipticRH](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/Arithmetic.lean#L42-L76). The completion specifies the existence of a positive integer conductor candidate and a sign in {1, −1}. This does not supply a program returning them. [RankCircuits/LT/Coda.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/LT/Coda.lean) supplies the modularity theorem used in the upper bound.
* The audit found a [quadratic-twist trace relation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/EC/Twist.lean#L49-L65) at smooth primes and [weak modularity under twisting](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/XL/Classic/Twist.lean#L67). Neither computes the required signs for the congruent-number curves. A search of the inspected sources did not locate a specialized sign formula or Tunnell's theorem.

### Finiteness and descent

* [ShaFiniteness.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness.lean#L38) gives `OAI.NumberTheory.ShaFiniteness.main`. The [elliptic-curve definition](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness/Statement.lean#L170-L185) uses the kernel of localization from continuous cocycles modulo coboundaries to the real and all p-adic completions.
* [ShaAV/Finiteness.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Finiteness.lean#L34-L49) supplies `SAV.main`, `SAV.afterBaseChange` and `SAV.mordellWeil`. [Theorem1_2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Statement/Finiteness.lean#L26-L35) states finiteness of `A.Sha k` for `k : Type` with field and number-field structures. The [abelian variety](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Statement/AbVar.lean#L26-L66) is a proper geometrically integral group scheme. Its points are morphisms over the base, in additive notation. Both the field and the point type are in universe zero. Applying this statement directly to Mathlib's affine Weierstrass points would require a comparison of models.
* In the two comparator targets, restriction maps use the identity on the coefficient representation. The [elliptic](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean#L100-L125) and [abelian-variety](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Comparator.lean#L103-L119) solutions prove finiteness by injection into the respective full localization kernels. Applications to Kummer theory can use those full kernels directly. No converse comparison is needed.
* [ShaAV/Selmer/Finite.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Selmer/Finite.lean#L204-L257) proves `pointSel_eq_zero`, `toSha_eq_zero` and `mem_range_toSha`. These identify the kernel of the point map, exactness at the finite-level Selmer group and the image in Sha. [Pow/Points.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Pow/Points.lean#L149) supplies the needed `PowAPI` instance. The [corank conclusion](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Statement/Selmer.lean#L192-L214) proved by [SAV.cor10](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV.lean#L18) concerns a direct limit. These constructions use noncomputable definitions and give no executable Selmer routine.

## Full verification requirements

The [upstream comparator instructions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/README.md) require `comparator`, `landrun` and `lean4export`. Run them in an isolated, complete checkout of the pinned commit. The extracted source subset alone does not contain the full Lake workspace.

```sh
cd lean
lake update
lake exe cache get
lake env comparator ComparatorChallenges/BSD.json
lake env comparator ComparatorChallenges/ShaFiniteness.json
lake env comparator ComparatorChallenges/ShaAV.json
```

Preserve the pinned manifest and check for dependency drift before recording any verification. The [Lake configuration](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/lakefile.lean#L167-L182) sets special elaboration options for RADCOM and precompilation for its Chase sublibrary. The [upstream README](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/README.md) discusses Linux memory mapping limits. All three comparator configurations disable Nanoda and list `propext`, `Classical.choice` and `Quot.sound` as permitted axioms.

## Connecting the decision, rank and residue theorems to the implementation

The local modules [EllipticRank.Statement](../../lean/OAI/NumberTheory/EllipticRank/Statement.lean) and [BSD.Statement](../../lean/OAI/NumberTheory/BSD/Statement.lean) are verbatim at the pin. Their Git blob IDs are respectively `7b904a5149a56ca3db1f3e84f9241452acd09f68` and `65f1e89407d3d3c9dd3264d5abd02aafbad492ca`. They define the product, point rank, inequalities and equality. They supply no proof of the lower bound.

[WithFamily.lean](WithFamily.lean) is a separate integration target for a complete upstream build. It uses `OAI.NumberTheory.BSD.main` to derive both the computability theorem and the solver guarantees. It uses `OAI.NumberTheory.BSD.rankLowerBound` to derive the residue theorem. For general rank and rational angles it also imports the [proof of modularity](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/LT/Coda.lean), `OAI.NumberTheory.RankCircuits.LT.modularity`. Its conclusion is the bundled [modularity statement](../../lean/OAI/NumberTheory/RankCircuits/XL/Modularity.lean). The [rank theorem](../../lean/EffectiveBSD/Small/General.lean) uses these two mathematical inputs with no additional computability assumptions. This optional file was **not built in the standalone verification**. No result of running its axiom check is claimed.

For example, on Linux, after building the local library and the matching pinned upstream workspace, use absolute paths in the following commands. Place the complete upstream search path before the local path so that all `OAI` modules come from that checkout.

```sh
cd "$OPENAI_MATH/lean"
lake build OAI.NumberTheory.BSD OAI.NumberTheory.RankCircuits.LT.Coda
lake env sh -c 'LEAN_PATH="$LEAN_PATH:$1/lean/.lake/build/lib/lean" lean -j1 -s65536 "$1/verification/upstream/WithFamily.lean"' sh "$EFFECTIVE_BSD"
```

This is a check of the integration. A separate upstream proof audit still needs the full comparator workflow above.
