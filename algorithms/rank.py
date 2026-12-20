"""Rank over Q by finite doubling tests and nonvanishing certificates.

Uses the announced rank equality cited in the manuscript. Standard Python
only. Exact arithmetic throughout. The search has no preset height cap.
A certificate records positive evidence, not a numerical assertion of zero.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import count
from pathlib import Path

from .analytic import derivative, fe_trial, functional_equation
from .euler import EulerData
from .fibers import Curve
from .numerals import decode, encode, ratio

VERSION = "effective-bsd-rank-1"
NAMES = ("a1", "a2", "a3", "a4", "a6")


def _model(curve):
    return [ratio(getattr(curve, n)) for n in NAMES]


def _adjoin(curve, sums, point):
    """Extend an independent family of classes if possible.

    The input and output of this helper use the scaled integral short model.
    sums contains one subset sum per subset, starting with the identity.
    """
    additional = []
    for q in sums:
        target = curve._sum(point, q)
        if curve._fiber(target):
            return False
        additional.append(target)
    sums.extend(additional)
    return True


def _lower(dim, torsion):
    # #G/2G = 2**rank * #G[2] and #G[2] is 1, 2, or 4.
    if torsion not in (1, 2, 4):
        raise ArithmeticError("unexpected rational 2-torsion order")
    return max(0, dim - (torsion.bit_length() - 1))


def _encoded_point(curve, point):
    x, y = curve._from_short(point)
    return [ratio(x), ratio(y)]


def certificate(curve: Curve) -> dict:
    """Find an exact rank certificate. Termination uses rank BSD and modularity."""
    data = EulerData(curve)
    trials = []
    n, w = functional_equation(data, trace=trials)
    # Change to a small integral short equation for point enumeration.
    # For short models the intervening translations and shear cancel.
    search = Curve(*data.model)
    u = F(data.reduction_scale, search.scale)
    if search.a * u**4 != curve.a or search.b * u**6 != curve.b:
        raise ArithmeticError("inconsistent change of model")
    torsion = len(search.two_torsion())
    sums, basis = [None], []
    for i in count():
        h = 16 + 4*i
        height = 0 if i == 0 else 1 << (i-1)
        for point in search._short_points(height):
            # The negative of P gives the same class. Ignore earlier stages.
            if point is None or point[1] < 0:
                continue
            x = point[0]
            if max(abs(x.numerator), x.denominator) <= height // 2:
                continue
            if _adjoin(search, sums, point):
                original = (u**2 * x, u**3 * point[1])
                basis.append(_encoded_point(curve, original))
        k = _lower(len(basis), torsion)
        value = derivative(data, n, w, k, h)
        if value.excludes_zero():
            return {
                "format": VERSION, "model": _model(curve),
                "conductor": n, "sign": w, "fe_trials": [list(t) for t in trials],
                "two_torsion_order": torsion, "independent_mod_two": basis,
                "rank": k, "accuracy": h,
                "completed_derivative": dict(value._asdict()),
            }


def rank(curve: Curve) -> int:
    """Return the Mordell-Weil rank of a nonsingular rational input curve."""
    return certificate(curve)["rank"]


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _int(x):
    _require(type(x) is int, "integer expected")
    return x


def certificate_curve(record: dict) -> Curve:
    _require(isinstance(record, dict) and record.get("format") == VERSION,
             "unknown certificate format")
    model = record.get("model")
    _require(isinstance(model, list) and len(model) == 5 and all(type(x) is str for x in model),
             "expected five rational coefficients")
    return Curve(*model)


def verify(curve: Curve, record: dict) -> int:
    """Recompute all finite witnesses for this curve. Never run the point search."""
    _require(certificate_curve(record) == curve and record["model"] == _model(curve),
             "curve mismatch")
    data = EulerData(curve)
    pairs = data.candidates
    trials = record.get("fe_trials")
    _require(isinstance(trials, list) and trials, "missing functional equation trials")
    for trial in trials:
        _require(isinstance(trial, list) and len(trial) == 3, "malformed trial")
        a, b, h = map(_int, trial)
        _require(a > 0 and b > 0 and h >= 0, "invalid trial parameters")
        pairs = fe_trial(data, pairs, F(a, b), h)
    n, w = _int(record.get("conductor")), _int(record.get("sign"))
    _require(pairs == ((n, w),), "signed level has not been uniquely isolated")
    t = len(curve.two_torsion())
    _require(t == _int(record.get("two_torsion_order")), "torsion order mismatch")
    basis = record.get("independent_mod_two")
    _require(isinstance(basis, list), "missing point witnesses")
    sums = [None]
    for P in basis:
        _require(isinstance(P, list) and len(P) == 2 and all(type(s) is str for s in P),
                 "malformed rational point")
        _require(_adjoin(curve, sums, curve._to_short(P)), "dependent modulo doubling")
    k = _lower(len(basis), t)
    _require(_int(record.get("rank")) == k, "lower bound mismatch")
    h = _int(record.get("accuracy"))
    value = derivative(data, n, w, k, h)
    given = record.get("completed_derivative")
    _require(isinstance(given, dict) and all(type(x) is int for x in given.values())
             and given == value._asdict(), "derivative interval mismatch")
    _require(value.excludes_zero(), "central nonvanishing has not been certified")
    return k


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coefficients", nargs="*", metavar="a",
                        help="a1 a2 a3 a4 a6, e.g. 0 1 1 -2 0. Use -- before negative fractions.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, help="write a JSON certificate to a new file")
    mode.add_argument("--verify", type=Path, help="check an existing JSON certificate")
    args = parser.parse_args()
    try:
        if args.verify:
            record = decode(args.verify.read_text(encoding="utf8"))
            if args.coefficients and len(args.coefficients) != 5:
                raise ValueError("supply all five coefficients, or none to read them from the file")
            curve = Curve(*args.coefficients) if args.coefficients else certificate_curve(record)
            r = verify(curve, record)
            print("Checked", _model(curve), "rank =", r)
        else:
            if len(args.coefficients) != 5:
                raise ValueError("supply a1 a2 a3 a4 a6")
            curve = Curve(*args.coefficients)
            record = certificate(curve)
            verify(curve, record)
            result = encode(record)
            if args.output:
                with args.output.open("x", encoding="utf8", newline="\n") as f:
                    f.write(result)
                print("Checked rank =", record["rank"], "in", args.output)
            else:
                print(result, end="")
    except (ValueError, ArithmeticError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
