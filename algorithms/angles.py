"""Rational triangles with cosine s/r and area n*sqrt(r*r-s*s).

The inputs are n, s, r in this order. Take n > 0, |s| < r and gcd(s,r) = 1.
A yes certificate consists only of the three positive rational sides.
A no certificate uses rank zero and a check of the full torsion subgroup.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
from math import gcd
from pathlib import Path

from .congruent import squarefree_part
from .fibers import Curve
from .mordell_weil import torsion_points
from .numerals import decode, encode, integer, ratio, rational
from .rank import certificate as rank_certificate, verify as verify_rank

VERSION = "effective-bsd-angle-1"


def _check(n, s, r):
    if any(type(v) is not int for v in (n, s, r)):
        raise TypeError("n, s and r must be integers")
    if n <= 0 or abs(s) >= r or gcd(s, r) != 1:
        raise ValueError("require n > 0, |s| < r and gcd(s,r) = 1")


def curve(n: int, s: int, r: int) -> Curve:
    """Return the actual angle curve, without square reduction."""
    _check(n, s, r)
    return Curve(0, 2*s*n, 0, -(r*r-s*s)*n*n, 0)


def check_sides(n: int, s: int, r: int, sides) -> bool:
    """An independent rational check, with c opposite the specified angle."""
    _check(n, s, r)
    a, b, c = map(rational, sides)
    return (min(a, b, c) > 0 and abs(a-b) < c < a+b and a*b == 2*r*n
            and c*c == a*a+b*b-4*s*n)


def triangle_point(n: int, s: int, r: int, sides):
    """Map a valid triangle to a rational point with nonzero y-coordinate."""
    a, b, c = map(rational, sides)
    if not check_sides(n, s, r, (a, b, c)):
        raise ValueError("invalid triangle")
    x = (a*a-2*s*n+a*c)/2
    return x, a*x


def point_triangle(n: int, s: int, r: int, point):
    """Map any rational point off the two-torsion to a positive triangle."""
    E = curve(n, s, r)
    if point is None:
        raise ValueError("the point at infinity is excluded")
    x, y = map(rational, point)
    if not y or y*y != x*(x*x+E.a2*x+E.a4):
        raise ValueError("need a point on the curve with y nonzero")
    a = abs(y/x)
    sides = (a, 2*r*n/a, (x*x+(r*r-s*s)*n*n)/abs(y))
    if not check_sides(n, s, r, sides):
        raise ArithmeticError("inconsistent conversion from a point")
    return sides


def _extra_torsion(E):
    return next((P for P in torsion_points(E) if P is not None and P[1]), None)


def certificate(n: int, s: int, r: int) -> dict:
    """Find a triangle or certify nonexistence. Uses rank BSD for the rank step."""
    _check(n, s, r)
    d, k = squarefree_part(n)
    E = curve(d, s, r)
    record = {"format": VERSION, "n": n, "s": s, "r": r}
    P = _extra_torsion(E)
    if P is None:
        proof = rank_certificate(E)
        rank = verify_rank(E, proof)
        if rank == 0:
            return {**record, "rank_zero": proof}
        # The certificate has rank+2 independent classes modulo doubling.
        # At most two independent classes can have representatives in E[2].
        P = next((Q for Q in proof["independent_mod_two"] if rational(Q[1])), None)
        if P is None:
            raise ArithmeticError("missing a nonexceptional point in a positive-rank certificate")
    sides = point_triangle(d, s, r, P)
    return {**record, "triangle": [ratio(k*v) for v in sides]}


def verify(n: int, s: int, r: int, record: dict) -> bool:
    """Return the verified yes/no answer. Raise an exception for invalid evidence."""
    _check(n, s, r)
    header = {"format": VERSION, "n": n, "s": s, "r": r}
    if (type(record) is not dict or any(record.get(key) != v for key, v in header.items())
            or any(type(record[key]) is not int for key in ("n", "s", "r"))):
        raise ValueError("certificate header mismatch")
    if set(record) == set(header) | {"triangle"}:
        sides = record["triangle"]
        if (type(sides) is not list or len(sides) != 3 or not all(type(x) is str for x in sides)
                or not check_sides(n, s, r, sides)):
            raise ValueError("invalid triangle")
        return True
    if set(record) != set(header) | {"rank_zero"} or type(record["rank_zero"]) is not dict:
        raise ValueError("invalid negative certificate")
    d, _ = squarefree_part(n)
    E = curve(d, s, r)
    if verify_rank(E, record["rank_zero"]) != 0 or _extra_torsion(E) is not None:
        raise ValueError("rank zero and no extra torsion are both required")
    return False


def decide(n: int, s: int, r: int) -> bool:
    """Decide the specified angle problem, including torsion exceptions."""
    return verify(n, s, r, certificate(n, s, r))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("n", "s", "r"):
        parser.add_argument(key, type=integer)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, help="save evidence in a new file")
    mode.add_argument("--verify", type=Path, help="check a saved certificate")
    args = parser.parse_args()
    try:
        inputs = (args.n, args.s, args.r)
        record = (decode(args.verify.read_text(encoding="utf8")) if args.verify
                  else certificate(*inputs))
        result = verify(*inputs, record)
        if args.output:
            with args.output.open("x", encoding="utf8", newline="\n") as f:
                f.write(encode(record))
        if args.verify or args.output:
            print("yes" if result else "no")
        else:
            print(encode(record), end="")
    except (TypeError, ValueError, ArithmeticError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
