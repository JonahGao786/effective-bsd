"""Two independent free classes for the positive-sign zero coefficients.

The record includes two rational points for each angle problem. Verification
of the lower bound uses rational arithmetic and the structure of E(Q)/2E(Q).
"""

import argparse
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from algorithms.angles import curve, point_triangle
from algorithms.congruent import squarefree_part
from algorithms.im_shin import ImShin
from algorithms.numerals import encode, decode, rational, ratio

SAVED = Path(__file__).resolve().parents[1]/"verification/examples/angle-witnesses.json"


def cases(paper):
    forms = ImShin(paper)
    for s in (-4, -3, 3, 4):
        for m in range(1, 151, 2):
            if squarefree_part(m)[1] == 1:
                for n in (m, 2*m):
                    if forms.analyze(n, s).coefficient == (0, 0):
                        yield n, s


def initial(s, n):
    return [None, (0, 0), (n*(5-s), 0), (-n*(5+s), 0)]


def extend(E, sums, point):
    new = [E.add(P, point) for P in sums]
    if any(E.halves(Q) for Q in new):
        return False
    sums.extend(new)
    return True


def find(n, s, bound):
    """Search square classes of the abscissa, keeping original rational coordinates."""
    E = curve(n, s, 5)
    sums, basis = initial(s, n), []
    product = (25-s*s)*n
    divisors = [a for a in range(1, product+1)
                if product % a == 0 and squarefree_part(a)[1] == 1]
    for v in range(1, bound+1):
        for a in divisors:
            for u in range(1, 20*bound+1):
                if gcd(a*u, v) != 1:
                    continue
                for X in (a*u*u, -a*u*u):
                    num = X*(X-n*(5-s)*v*v)*(X+n*(5+s)*v*v)
                    if num <= 0:
                        continue
                    y = isqrt(num)
                    if y*y != num:
                        continue
                    P = F(X, v*v), F(y, v**3)
                    if extend(E, sums, P):
                        basis.append(list(map(ratio, P)))
                        if len(basis) == 2:
                            return basis
    return basis


def verify(records):
    seen = set()
    for n, s, basis in records:
        E = curve(n, s, 5)
        if len(basis) != 2 or (n, s) in seen:
            raise ValueError("missing or repeated record")
        seen.add((n, s))
        sums = initial(s, n)
        if any(E.halves(P) for P in sums[1:]):
            raise ValueError("rational two-torsion classes are dependent")
        for pair in basis:
            point = tuple(map(rational, pair))
            point_triangle(n, s, 5, point)
            if not extend(E, sums, point):
                raise ValueError("dependent doubling classes")
        if len(set(sums)) != 16:
            raise ValueError("wrong number of classes")
    return seen


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", type=Path, nargs="?")
    parser.add_argument("--generate", type=Path)
    parser.add_argument("--bound", type=int, default=64)
    args = parser.parse_args()
    if args.generate:
        if not args.paper:
            parser.error("supply arXiv v2 HTML for generation")
        records = []
        for n, s in cases(args.paper):
            basis = find(n, s, args.bound)
            if len(basis) < 2:
                print("incomplete", n, s, len(basis), flush=True)
            records.append([n, s, basis])
        verify(records)
        with args.generate.open("x", encoding="utf8", newline="\n") as f:
            f.write(encode(records))
    else:
        records = decode(SAVED.read_text(encoding="utf8"))
    selection = verify(records)
    if args.paper and selection != set(cases(args.paper)):
        raise ValueError("witnesses do not cover exactly the selected twists")
    print("Verified rank at least two and two triangle witnesses in", len(selection), "cases")
