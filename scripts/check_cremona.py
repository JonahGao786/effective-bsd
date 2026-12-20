"""Check the local arithmetic against J. E. Cremona's ecdata tables 2 and 3.

Run with regular (non-optimized) Python. Download these files separately
from https://johncremona.github.io/ecdata/ using the 1–9999 dropdowns for
allgens and aplist. Pass their containing directory on the command line.
This script neither downloads data nor modifies the files.

    python -B -m scripts.check_cremona path/to/tables

Table 2 gives a minimal model and Mordell–Weil generators. Table 3 gives
the prime eigenvalues below 100 with Atkin–Lehner signs at the bad primes.
At p dividing N exactly once, a_p is minus this sign. When p² divides N,
a_p is zero.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

from algorithms.fibers import Curve
from algorithms.euler import EulerData, discriminant
from algorithms.analytic import functional_equation


PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
          43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
HASHES = {
    "allgens": "d4200efe89ce8cb7874040711878fa11f04468e3181e9b8e43fd0f84ae0f1175",
    "aplist": "a1cc11fb2c53b58bcf03600cd67d8d9133a14381f1df9dac7b096c20699eca65",
}


def rows(folder: Path, name: str):
    path = folder / (name + ".00000-09999")
    data = path.read_bytes()
    if sha256(data).hexdigest() != HASHES[name]:
        raise ValueError(f"{path} differs from the reference table")
    for line in data.decode("ascii").splitlines():
        yield line.split()


def expected_traces(folder: Path):
    lookup = {}
    for conductor, iso, *columns in rows(folder, "aplist"):
        level = int(conductor)
        entries = list(zip(PRIMES, columns[:25]))
        entries += [(int(c[2:-1]), c[0]) for c in columns[25:]]
        traces = {}
        for p, value in entries:
            if level % p:
                traces[p] = int(value)
            else:
                w = {"+": 1, "-": -1}[value]
                traces[p] = -w if level % (p*p) else 0
        lookup[level, iso] = traces
    assert len(lookup) == 38042
    return lookup


def check(folder: Path):
    if not __debug__:
        raise RuntimeError("This test requires assertions enabled")
    lookup = expected_traces(folder)
    frequencies, counts = Counter(), Counter()
    for conductor, iso, label, coeffs, rank, tors, *gens in rows(folder, "allgens"):
        key = conductor + iso + label
        model = tuple(map(int, coeffs[1:-1].split(",")))
        curve = Curve(*model)
        level = int(conductor)
        data = EulerData(curve)
        assert data.discriminant == discriminant(model), key
        assert level in data.conductors, key
        frequencies[len(data.conductors)] += 1
        if level <= 500 and label == "1":
            history = []
            assert functional_equation(data, trace=history) == (level, (-1)**int(rank)), key
            counts["signed_levels"] += 1
            counts["trials"] += len(history)
        traces = lookup[level, iso]
        assert all(p in traces for p, _ in data.bad_primes), key
        for p, a in traces.items():
            assert data.ap(p) == a, (key, p, a, data.ap(p))
        counts["curves"] += 1
        counts["traces"] += len(traces)
        orders = [int(t) for t in tors[1:-1].split(",") if t]
        two = 1 << sum(t % 2 == 0 for t in orders)
        assert len(curve.two_torsion()) == two, key
        assert len(gens) == int(rank) + len(orders), key
        for j, point in enumerate(gens):
            X, Y, Z = map(int, point[1:-1].split(":"))
            P = Fraction(X, Z), Fraction(Y, Z)
            if j < int(rank):
                assert not curve.halves(P), (key, j)
                counts["free_generators"] += 1
            else:
                t = orders[j-int(rank)]
                assert len(curve.halves(P)) == (two if t % 2 else 0), (key, j)
                counts["torsion_generators"] += 1
            halves = curve.halves(curve.add(P, P))
            assert P in halves and len(halves) == two, (key, j)
            counts["doubles"] += 1
    assert counts == Counter(signed_levels=971, trials=1012, curves=64687, traces=1632716, free_generators=36650,
                             torsion_generators=41165, doubles=77815)
    print("Checks passed", dict(counts))
    print("Curves by number of candidate conductors", dict(sorted(frequencies.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Check against Cremona tables 2 and 3")
    parser.add_argument("folder", type=Path, help="directory containing the two tables")
    check(parser.parse_args().folder)
