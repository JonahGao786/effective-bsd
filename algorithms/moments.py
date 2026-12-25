"""Rank certificates using only traces away from an integral discriminant.

No signed level, minimal model or bad local data are requested. Logarithmic
trapezoidal quadrature computes all incomplete Mellin moments. Every error
estimate and rounding step uses integers. See references/moments.md.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import count
from math import factorial, gcd, isqrt, prod
from pathlib import Path
from typing import NamedTuple

from .analytic import Bound, _finish, _nat, _series, _small_after_shift
from .enclosure import Grid, ZERO
from .euler import _check_prime, _factor, _trace, discriminant
from .fibers import Curve
from .numerals import decode, encode
from .rank import NAMES, _adjoin, _encoded_point, _int, _lower, _model, _require

VERSION = "effective-bsd-moment-1"
WEIGHTS = (1, 2, 3, 4, 6)


def integral_model(curve: Curve):
    """Scale by the least positive integer clearing all weighted denominators."""
    coeffs = [getattr(curve, name) for name in NAMES]
    valuations = {}
    for a, weight in zip(coeffs, WEIGHTS):
        for p, e in _factor(a.denominator):
            valuations[p] = max(valuations.get(p, 0), (e+weight-1)//weight)
    u = prod(p**e for p, e in valuations.items())
    return tuple(a.numerator * (u**w // a.denominator) for a, w in zip(coeffs, WEIGHTS))


class GoodTraces:
    """Coefficients from a promised trace oracle outside a finite set of primes.

    The omitted set must contain all primes of bad reduction. The built-in
    bound uses only this set. For a model use the Retained subclass below.
    """

    def __init__(self, omitted, prime_trace):
        primes = tuple(omitted)
        for p in primes:
            _check_prime(p)
        if len(set(primes)) != len(primes):
            raise ValueError("omitted primes must be distinct")
        self.omitted = tuple(sorted(primes))
        self.radical = prod(primes)
        self.common_level = self.radical**2 * (64 if 2 in primes else 1) * (27 if 3 in primes else 1)
        self._set_scale(self.common_level)
        self._prime_trace = prime_trace
        self._coeffs = [0, 1]

    def _set_scale(self, q):
        self.scale_bound = q
        self.growth = 144 * 3**len(self.omitted) * q**3

    def coefficients(self, limit: int):
        """All b_n, 0 <= n <= limit, with b_0 = 0."""
        _nat(limit)
        start = len(self._coeffs)
        if start <= limit:
            divisor = [0] * (limit + 1)
            for p in range(2, isqrt(limit) + 1):
                if not divisor[p]:
                    for n in range(p*p, limit + 1, p):
                        divisor[n] = p
            c = self._coeffs
            for n in range(start, limit + 1):
                if gcd(n, self.radical) != 1:
                    c.append(0)
                elif not divisor[n]:
                    trace = self._prime_trace(n)
                    if type(trace) is not int or abs(trace) > n:
                        raise ValueError("expected an integral good trace of absolute value at most p")
                    c.append(trace)
                else:
                    p = divisor[n]
                    q = n // p
                    c.append(c[p]*c[q] - (p*c[q//p] if q % p == 0 else 0))
        return self._coeffs[:limit+1]


class Retained(GoodTraces):
    """The incomplete Euler product for a rational long equation."""

    def __init__(self, curve: Curve, *, omit=()):
        self.model = integral_model(curve)
        self.delta = abs(discriminant(self.model))
        if self.delta == 0:
            raise ValueError("singular curve")
        extra = tuple(omit)
        for p in extra:
            _check_prime(p)
        primes = {p for p, _ in _factor(self.delta)}.union(extra)
        super().__init__(primes, lambda p: _trace(self.model, self.delta, p))
        # Every dilation d has N*d dividing lcm(D, rad(S)^2).
        r2 = self.radical**2
        self._set_scale(self.delta // gcd(self.delta, r2) * r2)


class Mesh(NamedTuple):

    q: int
    left: int
    right: int
    lengths: tuple[int, ...]


def _side(step, factor, scale, bits):
    """Choose j so the omitted mesh in this direction costs <= 2^-bits."""
    t, j = F(1), 0
    while not _small_after_shift(factor / (2*t*t), (7*t)//scale - bits):
        t *= step
        j += 1
    return j


def _length(t, weight, bits):
    """Least m satisfying the telescoping exponential tail test."""
    c = 144 * weight / t**3

    def enough(m):
        return _small_after_shift(c / (m+1), (7*(m+1)*t)//1 - bits)

    if enough(0):
        return 0
    lo, hi = 0, 1
    while not enough(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if enough(mid):
            hi = mid
        else:
            lo = mid
    return hi


def mesh(data: Retained, order: int, h: int = 12) -> Mesh:
    """All grid and truncation choices, independent of working precision."""
    _nat(order)
    _nat(h)
    bits = h + 6
    fac = factorial(order)
    H = data.growth
    q = (bits + (48 * fac * (H+144)).bit_length() + 7) // 8
    # step <= exp(1/q) <= upper, by Taylor and a geometric remainder.
    step = sum(F(1, factorial(i)*q**i) for i in range(5))
    upper = step + F(1, 100*q**5)
    left = _side(step, H*fac, data.scale_bound, bits)
    right = _side(step, 144*fac, 1, bits)
    lengths = []
    for j in range(-left, right+1):
        t = upper**j if j < 0 else step**j
        weight = F(left+right+1, q) * F(abs(j), q)**order
        lengths.append(_length(t, weight, bits))
    return Mesh(q, left, right, tuple(lengths))


def moment(data: Retained, order: int, h: int = 12) -> Bound:
    """Enclose integral g_D(t) log(t)^order dt on (0,infinity) to width 2^-h."""
    q, left, _, lengths = mesh(data, order, h)
    m = max(lengths)
    coeffs = data.coefficients(m)
    bits = h + 38 + 4*m.bit_length() + order * len(lengths).bit_length()
    while True:
        grid = Grid(bits)
        value = ZERO
        for j, n in enumerate(lengths, -left):
            if not n:
                continue
            t = grid.exp_neg(grid.rational(abs(j), q))
            if j > 0:
                if t.low <= 0:
                    break
                t = grid.reciprocal(t)
            z = grid.exp_neg(grid.mul(grid.pi.times(2), t))
            form = _series(grid, coeffs[:n+1], z)
            value += grid.scale(grid.mul(t, form), F(j, q)**order / q)
        else:
            # Mesh error, two omitted half-lines and all Fourier tails.
            value = value.widen(4 << (bits-h-6))
            result = _finish(grid, value, h)
            if result is not None:
                return result
        bits *= 2


def certificate(curve: Curve) -> dict:
    """Dovetail point classes with increasing precision of one incomplete moment."""
    data = Retained(curve)
    torsion = len(curve.two_torsion())
    sums, basis = [None], []
    for stage in count():
        height = 1 << stage
        for point in curve._short_points(height):
            if point is None or point[1] < 0:
                continue
            x = point[0]
            if max(abs(x.numerator), x.denominator) <= height // 2:
                continue
            if _adjoin(curve, sums, point):
                basis.append(_encoded_point(curve, point))
        k = _lower(len(basis), torsion)
        h = 8 + 2*stage
        value = moment(data, k, h)
        if value.excludes_zero():
            return {
                "format": VERSION, "model": _model(curve),
                "abs_discriminant": data.delta, "omitted": list(data.omitted),
                "two_torsion_order": torsion, "independent_mod_two": basis,
                "rank": k, "accuracy": h, "moment": dict(value._asdict()),
            }


def rank(curve: Curve) -> int:
    return certificate(curve)["rank"]


def certificate_curve(record: dict) -> Curve:
    _require(isinstance(record, dict) and record.get("format") == VERSION,
             "unknown moment certificate format")
    model = record.get("model")
    _require(isinstance(model, list) and len(model) == 5 and all(type(x) is str for x in model),
             "expected five rational coefficients")
    return Curve(*model)


def verify(curve: Curve, record: dict) -> int:
    """Check a moment certificate without repeating rational point enumeration."""
    _require(certificate_curve(record) == curve and record["model"] == _model(curve),
             "curve mismatch")
    data = Retained(curve)
    _require(_int(record.get("abs_discriminant")) == data.delta, "discriminant mismatch")
    omitted = record.get("omitted")
    _require(isinstance(omitted, list) and tuple(map(_int, omitted)) == data.omitted,
             "wrong omitted primes")
    torsion = len(curve.two_torsion())
    _require(_int(record.get("two_torsion_order")) == torsion, "torsion order mismatch")
    basis = record.get("independent_mod_two")
    _require(isinstance(basis, list), "missing point witnesses")
    sums = [None]
    for point in basis:
        _require(isinstance(point, list) and len(point) == 2 and all(type(x) is str for x in point),
                 "invalid point encoding")
        _require(_adjoin(curve, sums, curve._to_short(point)), "dependent point classes")
    k = _lower(len(basis), torsion)
    _require(_int(record.get("rank")) == k, "incorrect lower bound")
    value = moment(data, k, _int(record.get("accuracy")))
    given = record.get("moment")
    _require(isinstance(given, dict) and all(type(x) is int for x in given.values())
             and given == value._asdict(), "moment interval mismatch")
    _require(value.excludes_zero(), "moment does not certify nonvanishing")
    return k


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coefficients", nargs="*", metavar="a",
                        help="a1 a2 a3 a4 a6. Use -- before negative fractions.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, help="write a new rank certificate")
    mode.add_argument("--verify", type=Path, help="check an existing certificate")
    mode.add_argument("--order", type=int, help="enclose this moment alone")
    parser.add_argument("--bits", type=int, help="width at most 2^-bits with --order (default 12)")
    args = parser.parse_args()
    try:
        if args.bits is not None and args.order is None:
            raise ValueError("--bits requires --order")
        if args.verify:
            record = decode(args.verify.read_text(encoding="utf8"))
            if args.coefficients and len(args.coefficients) != 5:
                raise ValueError("supply all five coefficients or omit them to use the file")
            curve = Curve(*args.coefficients) if args.coefficients else certificate_curve(record)
            print("Checked", _model(curve), "rank =", verify(curve, record))
            return
        if len(args.coefficients) != 5:
            raise ValueError("supply a1 a2 a3 a4 a6")
        curve = Curve(*args.coefficients)
        if args.order is not None:
            value = moment(Retained(curve), args.order, 12 if args.bits is None else args.bits)
            print(encode(dict(value._asdict())), end="")
            return
        record = certificate(curve)
        result = encode(record)
        if args.output:
            with args.output.open("x", encoding="utf8", newline="\n") as f:
                f.write(result)
            print("Rank certificate written to", args.output)
        else:
            print(result, end="")
    except (ValueError, ArithmeticError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
