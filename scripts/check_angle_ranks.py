"""Check the rank-two angle samples using actual completed second derivatives.

Uses the two rational points in each record and the rank identity for the
upper bound. No theta series or central-value equality enters this test.
"""

import argparse
from pathlib import Path
from angle_witnesses import SAVED, verify
from check_angles import Twist, local_levels, require

from algorithms.analytic import derivative, functional_equation
from algorithms.angles import curve
from algorithms.euler import EulerData
from algorithms.numerals import decode


def check(path):
    cases = sorted(verify(decode(path.read_text(encoding="utf8"))))
    data = {j: (EulerData(curve(1, j, 5)), local_levels(j)) for j in (3, 4)}
    for n, s in cases:
        base, caps = data[abs(s)]
        euler = Twist(base, abs(s), n if s > 0 else -n, caps)
        N, sign = functional_equation(euler)
        result = derivative(euler, N, sign, 2, 24)
        require(result.excludes_zero(), ("inconclusive second derivative", n, s))
        print(n, s, N, sign, result.low, result.high, result.bits, flush=True)
    print("Verified second derivative nonvanishing and rank at least two in", len(cases), "cases")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", nargs="?", type=Path, default=SAVED)
    check(parser.parse_args().records)
