"""Cross-check bases, saturation and regulators against J. E. Cremona's tables.

Use Python without -O. Supply the directory containing the two unmodified
1-9999 tables from https://johncremona.github.io/ecdata/:

    python -B scripts/check_generators.py path/to/tables

Required names are allgens.00000-09999 and allbsd.00000-09999. This script
uses the tabulated ranks as inputs. It reads no rank certificates.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import gcd
from pathlib import Path
import sys

ROOT = next(parent for parent in Path(__file__).resolve().parents
            if (parent / "algorithms" / "fibers.py").is_file())
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from algorithms.fibers import Curve
from algorithms import mordell_weil as mw
from algorithms.regulator import regulator

HASHES = {
    "allgens": "d4200efe89ce8cb7874040711878fa11f04468e3181e9b8e43fd0f84ae0f1175",
    "allbsd": "b078b5226d276fbc64289833abfd8430e3f5969c657bc32f94db546e8f96e8fd",
}


def rows(folder, name):
    path = folder / (name + ".00000-09999")
    if sha256(path.read_bytes()).hexdigest() != HASHES[name]:
        raise ValueError(f"{path} differs from the reference table")
    with path.open(encoding="ascii") as handle:
        for line in handle:
            yield line.split()


def check(folder):
    if not __debug__:
        raise RuntimeError("This check requires assertions enabled")
    counts = Counter()
    structures = Counter()
    maximum = F(0)
    for entry, values in zip(rows(folder, "allgens"), rows(folder, "allbsd")):
        N, iso, number, coeffs, r, tors, *points = entry
        assert values[:5] == entry[:5]
        name = N+iso+number
        rank = int(r)
        E = Curve(*map(int, coeffs[1:-1].split(",")))
        model = mw._Model(E)
        bounds = mw._bounds(model)
        T = mw._torsion(model, bounds)
        factors = tuple(int(k) for k in tors[1:-1].split(",") if k)
        _, orders, _ = mw._torsion_basis(model.curve, T)
        assert orders == factors, name
        assert all(mw._height(p) <= bounds.torsion_limit for p in T), name
        structures[orders] += 1
        counts["torsion_groups"] += 1
        assert len(points) == rank + len(orders)
        gens = []
        for j, point in enumerate(points):
            X, Y, Z = map(int, point[1:-1].split(":"))
            P = F(X, Z), F(Y, Z)
            gens.append(P)
            Q = model.to_reduced(P)
            assert model.from_reduced(Q) == P, name
            if j >= rank:
                assert Q in T, name
            x = Q[0]
            u, v = x.numerator, x.denominator
            image = [sum(a*u**k*v**(4-k) for k, a in enumerate(row))
                     for row in model.quartics()]
            double_height = max(map(abs, image)) // gcd(*image)
            assert mw._height(Q)**4 <= bounds.duplication_loss * double_height, name
            counts["duplication_bounds"] += 1
        if int(N) > 500 and name not in ("4602a1", "5077a1", "5478j2"):
            continue
        free = gens[:rank]
        easy = all(mw._height(P) <= 64 for P in free)
        G = mw.from_known_rank(E, rank, () if easy else free)
        assert G.torsion_orders == factors, name
        assert all(G.point(G.coordinates(P)) == P for P in gens), name
        assert G.saturate(gens).index == 1, name
        counts["groups_under_501" if int(N) <= 500 else "additional_groups"] += 1
        counts["without_free_witnesses" if easy else "with_free_witnesses"] += 1
        if rank:
            counts["index_proof" if G.index_proof else "finite_height_proof"] += 1
            if G.initial_index > 1:
                counts["proper_subgroups_enlarged"] += 1
        lo, hi = regulator(G, h=60).endpoints()
        printed = values[9]
        reference = F(printed)
        unit = F(1, 10**len(printed.partition(".")[2]))
        assert reference-unit <= lo <= hi <= reference+unit, name
        maximum = max(maximum, abs((lo+hi)/2-reference)/unit)
        counts["regulators"] += 1
        if lo > reference+unit/2 or hi < reference-unit/2:
            counts["outside_half_last_digit"] += 1
    assert counts["torsion_groups"] == 64687
    assert counts["duplication_bounds"] == 77815
    assert counts["groups_under_501"] == 2214
    assert counts["additional_groups"] == 3
    assert counts["outside_half_last_digit"] == 8
    assert maximum < F(519, 1000)
    print("Largest midpoint discrepancy in units of the final decimal", maximum)
    print("Checks passed", dict(counts))
    print("Torsion factors", dict(sorted(structures.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    check(parser.parse_args().folder)
