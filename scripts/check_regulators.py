"""Compare selected rigorous regulators to a high-precision tangent calculation.

This numerical check never issues a certificate. For the eight curves with
the largest last-place differences, supply the same folder as for
check_generators.py. Without arguments check the rank-five example alone.
"""

import argparse
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import permutations
from math import gcd, prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from algorithms.fibers import Curve
from algorithms.mordell_weil import from_known_rank
from algorithms.numerals import decode
from algorithms.regulator import regulator
from scripts.check_generators import rows

SELECTED = {"58a1", "99a2", "117a2", "156a1", "262b1", "333a2", "405d1", "434a1"}


def dec(q):
    return D(q.numerator)/q.denominator


def height(E, P, steps):
    a, b, c, d = (int(x) for x in (E.a1, E.a2, E.a3, E.a4))
    Q = P
    for mult in range(1, 257):
        x, y = Q
        den = 2*y+a*x+c
        num = 3*x*x+2*b*x+d-a*y
        if gcd(den.numerator, num.numerator) == 1:
            break
        Q = E.add(Q, P)
    else:
        raise ArithmeticError("no small everywhere nonsingular multiple")
    # No finite correction for Q or its doubles. Use the real group law
    # directly, without homogenized quartics or interval routines.
    answer = D(x.denominator).ln()
    x, y = dec(x), dec(y)
    w = D(1)
    for _ in range(steps):
        den = 2*y+a*x+c
        slope = (3*x*x+2*b*x+d-a*y)/den
        x2 = slope**2+a*slope-b-2*x
        y = slope*(x-x2)-y-a*x2-c
        x = x2
        w /= 4
        answer += 2*w*abs(den).ln()
    answer += w*max(D(1), abs(x)).ln()
    return answer/(mult*mult)


def estimate(E, points, digits, steps):
    with localcontext() as ctx:
        ctx.prec = digits
        n = len(points)
        h = [height(E, P, steps) for P in points]
        gram = [[D(0)]*n for _ in range(n)]
        for i, P in enumerate(points):
            gram[i][i] = h[i]
            for j in range(i):
                value = height(E, E.add(P, points[j]), steps)
                gram[i][j] = gram[j][i] = (value-h[i]-h[j])/2
        # Leibniz determinant, practical on just these small examples.
        det = D(0)
        for perm in permutations(range(n)):
            inv = sum(v > perm[j] for i, v in enumerate(perm) for j in range(i+1, n))
            det += (-1)**inv*prod(gram[i][j] for i, j in enumerate(perm))
        return det


def check(label, E, basis):
    G = from_known_rank(E, len(basis), basis)
    sat = G.saturate(tuple(basis) + G.torsion_generators)
    if sat.index != 1 or len(sat.free_generators) != len(basis):
        raise ArithmeticError(f"{label} requires a basis modulo torsion")
    lo, hi = regulator(G, 100).endpoints()
    a = estimate(E, basis, 180, 70)
    b = estimate(E, basis, 260, 86)
    if not lo <= F(a) <= hi or not lo <= F(b) <= hi or abs(a-b) > D('1e-38'):
        raise ArithmeticError(f"regulator disagreement for {label}")
    print(label, format(b, '.36f'), "within rigorous bounds", flush=True)


def compare(folder):
    if folder:
        found = set()
        for N, iso, number, coeffs, rank, _, *points in rows(folder, "allgens"):
            name = N+iso+number
            if name in SELECTED:
                curve = Curve(*map(int, coeffs[1:-1].split(",")))
                basis = []
                for point in points[:int(rank)]:
                    X, Y, Z = map(int, point[1:-1].split(":"))
                    basis.append((F(X, Z), F(Y, Z)))
                check(name, curve, basis)
                found.add(name)
        if found != SELECTED:
            raise ValueError("expected eight further examples")
    path = ROOT / "verification/examples/group-19047851.json"
    record = decode(path.read_text(encoding="utf8"))
    basis = [tuple(map(F, P)) for P in record["free_basis"]]
    check("19047851", Curve(0, 0, 1, -79, 342), basis)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, nargs="?")
    compare(parser.parse_args().folder)
