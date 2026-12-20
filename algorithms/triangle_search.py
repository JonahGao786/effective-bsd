"""Race a Pythagorean triangle search against a certified Gaussian sum.

This alternative to the ternary count test produces positive witnesses.
Negative answers and guaranteed termination use the rank input in the paper.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import count
from math import gcd, isqrt
from pathlib import Path

from .congruent import squarefree_part
from .lattice import central_value
from .numerals import decode, encode, integer, ratio, rational

VERSION = "effective-bsd-triangle-1"


def witness(d: int, scale: int, start: int, stop: int):
    """Try coprime parameters start <= u < stop and 0 < v < u."""
    for u in range(start, stop):
        for v in range(1, u):
            if gcd(u, v) != 1:
                continue
            t = d*u*v*(u*u-v*v)
            k = isqrt(t)
            if k*k == t:
                factor = Fraction(d*scale, k)
                return tuple(factor*a for a in (u*u-v*v, 2*u*v, u*u+v*v))
    return None


def certificate(n: int) -> dict:
    d, scale = squarefree_part(n)
    header = {"format": VERSION, "n": n}
    start = 2
    for stage in count():
        stop = 1 + (64 << stage)
        sides = witness(d, scale, start, stop)
        if sides is not None:
            return {**header, "triangle": list(map(ratio, sides))}
        h = 12+2*stage
        interval = central_value(d, h)
        if interval.excludes_zero():
            return {**header, "accuracy": h, "central": interval._asdict()}
        start = stop


def verify(n: int, record: dict) -> bool:
    """Return the certified answer, raising an error for invalid evidence."""
    if type(n) is not int or n < 1:
        raise ValueError("a positive integer is required")
    if (type(record) is not dict or record.get("format") != VERSION
            or type(record.get("n")) is not int or record["n"] != n):
        raise ValueError("certificate header mismatch")
    if set(record) == {"format", "n", "triangle"}:
        sides = record["triangle"]
        if type(sides) is not list or len(sides) != 3 or any(type(x) is not str for x in sides):
            raise ValueError("malformed sides")
        a, b, c = map(rational, sides)
        if min(a, b, c) <= 0 or a*a+b*b != c*c or a*b != 2*n:
            raise ValueError("invalid right triangle")
        return True
    if set(record) != {"format", "n", "accuracy", "central"}:
        raise ValueError("malformed negative certificate")
    d, _ = squarefree_part(n)
    interval = central_value(d, record["accuracy"])
    if not interval.excludes_zero() or encode(interval._asdict()) != encode(record["central"]):
        raise ValueError("central value not certified nonzero")
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=integer)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path)
    mode.add_argument("--verify", type=Path)
    args = parser.parse_args()
    try:
        if args.verify:
            result = verify(args.n, decode(args.verify.read_text(encoding="utf8")))
            print("yes" if result else "no")
        else:
            record = certificate(args.n)
            if args.output:
                with args.output.open("x", encoding="utf8", newline="\n") as f:
                    f.write(encode(record))
            else:
                print(encode(record), end="")
    except (ValueError, OSError, TypeError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
