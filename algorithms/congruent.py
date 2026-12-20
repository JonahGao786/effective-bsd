"""Exact Tunnell tests for positive integers, using only Python's standard library.

The arithmetic counts are unconditional. Identifying a zero coefficient with
the existence of a triangle uses the rank input specified in the manuscript.
Each triple is ordered and signed, with a zero coordinate counted once.
"""

import argparse
from dataclasses import dataclass
from math import isqrt

from .numerals import decimal, integer


def _positive(n: int) -> None:
    if type(n) is not int:
        raise TypeError("a positive integer is required")
    if n <= 0:
        raise ValueError("a positive integer is required")


def squarefree_part(n: int) -> tuple[int, int]:
    """Return the unique positive (r, s) with n = r*s**2 and r squarefree."""
    _positive(n)
    r, s = n, 1
    k = 2
    while k * k <= r:
        square = k * k
        while r % square == 0:
            r //= square
            s *= k
        k += 1
    return r, s


@dataclass(frozen=True)
class Result:
    """Counts on the squarefree part, in the paper's (A, B) or (C, D) order."""

    n: int
    squarefree: int
    scale: int
    small_count: int
    total_count: int

    @property
    def coefficient(self) -> int:
        """Tunnell's a(r) for odd r, or b(r/2) for even r."""
        return self.small_count - self.total_count // 2

    @property
    def congruent(self) -> bool:
        return 2 * self.small_count == self.total_count


def _count(m: int, a: int) -> tuple[int, int]:
    """For odd m, count a*x² + y² + 8*z² = m for even z and for all z."""
    residue = m % 8
    if residue not in (1, 1 + a):
        return 0, 0
    parity = (residue - 1) // a
    even_z = total = 0
    for z in range(isqrt(m // 8) + 1):
        t = m - 8 * z * z
        subtotal = 0
        for x in range(parity, isqrt(t // a) + 1, 2):
            u = t - a * x * x  # odd and nonnegative, hence positive
            y = isqrt(u)
            if y * y == u:
                subtotal += 2 if x == 0 else 4  # both signs of y
        if z:
            subtotal *= 2
        total += subtotal
        if z % 2 == 0:
            even_z += subtotal
    return even_z, total


def analyze(n: int) -> Result:
    """Return square reduction, the two counts, coefficient and decision."""
    r, s = squarefree_part(n)
    m, a = (r, 2) if r % 2 else (r // 2, 4)
    small, total = _count(m, a)
    return Result(n, r, s, small, total)


def is_congruent(n: int) -> bool:
    """Decide the congruent number predicate under the paper's rank input."""
    return analyze(n).congruent


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="+", type=integer, help="positive integer")
    args = parser.parse_args()
    if any(n <= 0 for n in args.n):
        parser.error("inputs must be positive integers")
    for n in args.n:
        result = analyze(n)
        small, total = ("A", "B") if result.squarefree % 2 else ("C", "D")
        verdict = "yes" if result.congruent else "no"
        print(
            f"n={decimal(n)}  r={decimal(result.squarefree)}  s={decimal(result.scale)}  "
            f"{small}={decimal(result.small_count)}  {total}={decimal(result.total_count)}  "
            f"coefficient={decimal(result.coefficient)}  congruent={verdict}"
        )


if __name__ == "__main__":
    main()
