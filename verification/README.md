# Reproducing the calculations

Use Python 3.10 or later. No package installation is needed for the algorithms or tests.

```sh
python -B -m unittest discover -s tests -v
python -B -m algorithms.congruent 5 6 7 12 34 41 218
python -B -m algorithms.fibers 0 0 0 -36 0 --height 20
python -B -m algorithms.fibers 0 1 1 -2 0 --height 25
```

There are 98 tests. The signed-box histograms count ordered triples in the original four forms. The series check multiplies a truncated product and a theta series using integers. The elliptic tests use independent point enumeration, a long-model tangent formula, models with rational 4-torsion and large coordinate changes. The descent tests generate finite group models with known ranks and prescribed primary factors. These tests exercise the stopping rule without making claims about Selmer orders of arithmetic examples.

## Missing local factors and rank from given traces

```sh
python -B -m algorithms.recovery --packed 0 -1 1 0 0
python -B -m algorithms.recovery --omit 2 0 0 1 0 -7
python -B -m algorithms.trace_rank --verify verification/examples/trace11.json --omit 11 -- -2 -1 1 -2 4 -2 0
python -B -m algorithms.trace_rank --verify verification/examples/trace37.json
```

The [recovery tests](../tests/test_recovery.py) include the good-prime traces of the weight-two eta product at conductor 11 computed independently of a curve equation. Other cases cover an omitted prime of good reduction with trace zero, an additive prime, both signs and a nonminimal model. The [trace tests](../tests/test_trace_rank.py) cover two ranks and rejection of altered certificates. The last command reads the table from inside the certificate. Passing the table as in the preceding command binds the answer to separately supplied data. See the [recovery proof](../references/recovery.md) and [trace bound](../references/traces.md).

## Analytic rank

The [certificate guide](../references/analytic.md) specifies the numerical conventions and trust boundary. At the project root run

```sh
python -B -m algorithms.rank 0 1 1 -2 0
python -B -m algorithms.rank --verify verification/examples/rank2.json 0 1 1 -2 0
python -B -m scripts.check_ranks
python -B -m scripts.check_ranks --all --orders --regenerate
```

The short run checks ranks 0 through 3. The last command repeats the generator and verifier for ranks 0 through 5 and performs a second integration at two quadrature orders. The [recorded results](ranks.txt) include the highest derivatives tested. The largest conductor requires substantially more time. The two quadrature rules agreeing gives an independent numerical comparison for the integration. Their shared Fourier coefficients are checked separately on smaller conductors.

For the [local data comparison](../references/local.md), download Cremona's tables as described there and run `python -B -m scripts.check_cremona path/to/tables`. The script checks both SHA-256 digests and requires assertions enabled. See [the results](cremona.txt). These files are optional external references. None of the algorithms reads a database.

## Incomplete moments

The [second rank method](../references/moments.md) uses only good traces. It neither takes a signed level as input nor solves for it. Check the two included certificates from the repository root.

```sh
python -B -m algorithms.moments --verify verification/examples/moment11.json 0 -1 1 0 0
python -B -m algorithms.moments --verify verification/examples/moment37.json 0 0 1 -1 0
python -B -m algorithms.moments --order 0 --bits 8 0 0 1 -1 0
python -B -m unittest discover -s tests -p test_moments.py -v
```

The ranks are 0 and 1 respectively. The third command gives a zeroth moment interval containing zero and carries no rank conclusion by itself. The [cross-checks](../tests/test_moments.py) include derivatives through order six using the signed-level implementation, a check that no discarded prime is counted, and tampered certificates.

## Congruent numbers in batches

Run `python -B -m scripts.check_batch 10000000` to compare two complete arrays of signed coefficients. The [ten-million result](batch-10m.txt) includes the digest of the Boolean decisions. The [one-million comparison](batch-1m.txt) also checks a local copy of CN.rank. See [the implementation and data references](../references/batch.md).

## Full groups and regulators

```sh
python -B -m algorithms.group 0 1 1 -2 0 --regulator-bits 80
python -B -m algorithms.group --verify verification/examples/group-19047851.json
python -B scripts/check_generators.py path/to/tables
python -B scripts/check_regulators.py path/to/tables
```

The [group check](groups.txt) covers all seven group records. Run `python -B scripts/check_groups.py` to repeat it. The files named `group-*.json` include rank certificates and use the original Weierstrass coordinates. The verifier checks these records without a search for generators. [The group guide](../references/generators.md) explains the fields, the two proof methods and the data needed for the last two commands. See the [Cremona comparison](generators.txt) and [tangent-law check](regulators.txt). The latter repeats selected regulators numerically. The guaranteed error bound is supplied by the interval algorithm.

## Triangles and angles

```sh
python -B -m algorithms.triangle_search 6
python -B -m algorithms.triangle_search 2
python -B -m algorithms.angles 1 1 2
python -B scripts/angle_witnesses.py
python -B scripts/check_angle_ranks.py
```

The first two commands illustrate the [Gaussian method](../references/lattice.md). The third demonstrates a rational-angle torsion case. The [angle guide](../references/angles.md) gives the commands requiring the original Im–Shin HTML, the ellipsoid enumeration, and the formulas checked by [the comparison](angles.txt). The [rank-two results](angle-ranks.txt) use columns `n s N sign low high bits` for cosine `s/5`. Each interval has endpoints given by the two integers divided by 2 to the last column. The verification uses the two point witnesses and a nonvanishing second derivative.

## Lean and paper

The [Lean package](../lean/README.md) explains the effective theorems and remaining hypotheses. The [local proof checks](lean/README.md) and [Family 386 source audit](upstream/README.md) have separate reproduction instructions.

Rebuild the manuscript from its single source with TeX Live and pdfLaTeX. The script uses three passes without shell escape, a clean temporary directory and a fixed build timestamp. The compiler, font and package versions may affect binary output. The supplied PDF was built with TeX Live 2025.

```sh
python scripts/build_paper.py
```

## Algorithm for one specified prime

The following pseudocode uses the finite routines of §§2.1–2.2 of the paper. It describes the theoretical algorithm completely, including its scheduling. In the Python comparison module the routines that supply arithmetic data are caller arguments.

```text
T = cardinality of the rational fiber of [p] over the origin
S[0] = 1
for j = 1, 2, ...:
    R = [origin]
    for each point P with code length at most j:
        if no Q in R has [p]^{-1}(P-Q)(K) nonempty:
            append P to R
    S[j] = order of Sel_{p^j} by finite descent
    if p * length(R) * S[j-1] > T * S[j]:
        r = exact base-p logarithm of S[j]/S[j-1]
        for i = 0, ..., j:
            t = cardinality of [p^i]^{-1}(origin)(K)
            b[i] = exact base-p logarithm of S[i]/(t * p^(i*r))
        e[i] = b[i] - b[i-1] for i = 1, ..., j
        return r and e[i]-e[i+1] copies of Z/(p^i) for i = 1, ..., j-1
```

No leading coefficient, exceptional-prime bound or effective bound on the height of a generating set is used. For the analytic alternative the schedule is Theorem 3.3. For a direct decision without Tunnell, run the two finite tests immediately after Lemma 4.1.

## Evidence limits

The [status](../STATUS.md) distinguishes paper proofs, finite examples, code and verification. The release does not contain compiled Lean objects. A source inspection or a test pass cannot certify an upstream mathematical proof.
