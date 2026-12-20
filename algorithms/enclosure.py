"""Outward dyadic intervals for rank certificates. No float operations.

A Grid stores intervals as two integers in units of 2**(-bits).
Integer floor and ceiling, alternating series and a positive geometric
tail are the only rounding rules. See references/analytic.md.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from math import isqrt
from typing import NamedTuple


class Interval(NamedTuple):
    low: int
    high: int

    def __add__(self, other):
        return Interval(self.low + other.low, self.high + other.high)

    def __neg__(self):
        return Interval(-self.high, -self.low)

    def __sub__(self, other):
        return self + (-other)

    def times(self, k: int):
        if k >= 0:
            return Interval(self.low * k, self.high * k)
        return Interval(self.high * k, self.low * k)

    def over(self, k: int):
        """Divide by a positive integer, rounding outwards."""
        if k <= 0:
            raise ValueError("denominator must be positive")
        return Interval(self.low // k, -((-self.high) // k))

    def widen(self, units: int):
        if units < 0:
            raise ValueError("invalid error")
        return Interval(self.low - units, self.high + units)

    def excludes_zero(self):
        return self.low > 0 or self.high < 0

    def disjoint(self, other):
        return self.high < other.low or other.high < self.low


ZERO = Interval(0, 0)


class Grid:
    def __init__(self, bits: int):
        if type(bits) is not int or bits < 2:
            raise ValueError("precision must be an integer at least two")
        self.bits = bits
        self.unit = 1 << bits
        self.one = Interval(self.unit, self.unit)

    def rational(self, n: int, d: int = 1):
        return self.one.times(n).over(d)

    def scale(self, x: Interval, factor: Fraction):
        return x.times(factor.numerator).over(factor.denominator)

    def mul(self, x: Interval, y: Interval):
        a, b = x
        c, d = y
        corners = (a*c, a*d, b*c, b*d)
        return Interval(min(corners) >> self.bits, -((-max(corners)) >> self.bits))

    def reciprocal(self, x: Interval):
        if x.low <= 0:
            raise ValueError("interval must be strictly positive")
        square = self.unit**2
        return Interval(square // x.high, -((-square) // x.low))

    def inv_sqrt(self, n: int):
        """Rational bound for 1/sqrt(n) by the integer square root."""
        if type(n) is not int or n <= 0:
            raise ValueError("positive integer required")
        r = isqrt((self.unit**2) // n)
        return Interval(r, r if r*r*n == self.unit**2 else r + 1)

    def _series(self, d: int, alternating: bool):
        """Enclose atan(1/d) or atanh(1/d) for integer d >= 2."""
        power, j = d, 0
        value = ZERO
        while True:
            term = (2*j + 1) * power
            if term >= self.unit:
                # Next term at most one unit. Positive tail <= 4/3 units.
                return value.widen(1 if alternating else 2)
            sign = -1 if alternating and j % 2 else 1
            value += self.rational(sign, term)
            power *= d*d
            j += 1

    @property
    def pi(self):
        return _constants(self.bits)[0]

    @property
    def log_two(self):
        return _constants(self.bits)[1]

    @property
    def log_three_halves(self):
        return _constants(self.bits)[2]

    def exp_neg(self, x: Interval):
        """Enclose exp(-x) for a nonnegative interval, via range reduction."""
        if x.low < 0:
            raise ValueError("negative argument")
        if x.low >= self.unit * self.bits:
            # exp(-bits) < 2**(-bits).
            return Interval(0, 1)
        if not x.high:
            return self.one
        s = max(0, x.high.bit_length() - self.bits + 1)
        z = x.over(1 << s)
        # z <= 1/2. Remainder after j terms has absolute value
        # at most 1/(2**(j+1)*(j+1)!).
        term = total = self.one
        denominator, j = 1, 0
        while denominator < self.unit:
            j += 1
            term = self.mul(term, z).over(j)
            total = total - term if j % 2 else total + term
            denominator *= 2*j
        total = total.widen(1)
        value = Interval(max(0, total.low), min(self.unit, total.high))
        for _ in range(s):
            value = self.mul(value, value)
        return value


@lru_cache(maxsize=32)
def _constants(bits):
    g = Grid(bits)
    # Machin's identity and log((d+1)/(d-1)) = 2 atanh(1/d).
    pi = g._series(5, True).times(16) - g._series(239, True).times(4)
    return pi, g._series(3, False).times(2), g._series(5, False).times(2)
