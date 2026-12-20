"""Recheck the released group certificates against their intended curves."""

from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from algorithms.fibers import Curve
from algorithms.group import verify
from algorithms.numerals import decode
from algorithms.rank import verify as verify_rank

EXAMPLES = ROOT / "verification/examples"
CASES = {
    "11a1": ((0, -1, 1, -10, -20), 0, (5,)),
    "37a1": ((0, 0, 1, -1, 0), 1, ()),
    "154a2": ((1, -1, 0, -469, 4029), 1, (2,)),
    "389a1": ((0, 1, 1, -2, 0), 2, ()),
    "5077a1": ((0, 0, 1, -7, 6), 3, ()),
    "234446a1": ((1, -1, 0, -79, 289), 4, ()),
    "19047851": ((0, 0, 1, -79, 342), 5, ()),
}


def check():
    for name, (coefficients, rank, factors) in CASES.items():
        path = EXAMPLES / ("group-" + name + ".json")
        record = decode(path.read_text(encoding="utf8"))
        G = verify(Curve(*coefficients), record)
        if (G.rank, G.torsion_orders) != (rank, factors) or "regulator" not in record:
            raise ArithmeticError("incorrect group for " + name)
        if rank == 5:
            cert = record["regulator"]
            lo, hi = (F(cert[k], 1 << cert["bits"]) for k in ("low", "high"))
            bounds = G.bounds
            if (bounds.duplication_loss, bounds.addition_constant,
                    record["height_limit"], len(record["representative_coordinates"]),
                    len(record["small_point_coordinates"])) != (F(4096, 889), 69868738, 33, 32, 24):
                raise ArithmeticError("rank-five height computation differs from the manuscript")
            if not F("14.79052757013112848150") <= lo <= hi <= F("14.79052757013112848151"):
                raise ArithmeticError("rank-five regulator differs from the manuscript")
        print(name, "rank", rank, "torsion", factors, "method", record["method"],
              "regulator accuracy", record["regulator"]["accuracy"], flush=True)
    proof = decode((EXAMPLES / "angle-equilateral-rank0.json").read_text(encoding="utf8"))
    E = Curve(0, 2, 0, -3, 0)
    if verify_rank(E, proof) != 0 or E.add((3, 6), (3, 6)) != (1, 0):
        raise ArithmeticError("equilateral torsion example failed")
    print("Verified all groups and the rank-zero equilateral example.")


if __name__ == "__main__":
    check()
