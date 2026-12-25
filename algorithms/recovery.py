"""Recover all missing Euler factors, conductor and sign using good data.

Given S containing the bad primes, and Q supported on S divisible by
N times the final dilation, all evaluations use only coefficients
coprime to S. Integer decisions use rational intervals. See the guide.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from math import gcd, prod
from typing import NamedTuple

from .analytic import _cutoff, _series, scaled_form
from .enclosure import Grid
from .euler import _factor
from .fibers import Curve
from .moments import GoodTraces, Retained
from .numerals import decimal, encode, integer, ratio


class Profile(NamedTuple):
    conductor: int
    sign: int
    local: dict[int, tuple[int, ...]]


def level(data: GoodTraces) -> int:
    """The common multiple of N*M used in both procedures."""
    return gcd(data.common_level, data.scale_bound)


def divisors(factors):
    items = [1]
    for p, e in factors:
        items = [n * p**j for n in items for j in range(e+1)]
    return items


class Series:
    """Read a retained series and insert specified factors by exact division."""

    def __init__(self, data, factors):
        self.data = data
        self.factors = factors

    def coefficients(self, n):
        b = self.data.coefficients(n)[:]
        for p, poly in self.factors.items():
            if len(poly) == 1:
                continue
            u = -poly[1]
            v = poly[2] if len(poly) > 2 else 0
            for j in range(p, n+1, p):
                k = j // p
                b[j] += u*b[k] - (v*b[k//p] if k % p == 0 else 0)
        return b


def _lead_options(S, Q):
    R = prod(S)
    if Q <= 0 or Q % (R*R) or set(p for p, _ in _factor(Q)) != set(S):
        raise ValueError("Q must have support S and contain its radical squared")
    for r in divisors(_factor(Q // (R*R))):
        # Active primes have conductor exponent plus degree exactly two.
        possible = ((p, 1) for p in S if Q // r % (p**3))
        for u in divisors(possible):
            for sign in (1, -1):
                yield r, u, sign


def _tail2(t):
    """Upper bound for the sum of k² exp(-2πkt) over k >= 1."""
    v = min(1 / (1 + 6*t), F(1, 1 << int(8*t)))
    return v*(1+v)/(1-v)**3


def _lead(data, S, Q, log):
    possible = list(_lead_options(S, Q))
    b = Q // prod(S)**2
    t = F(1, b * min(S, default=1))
    while True:
        bits = 12 + prod(S).bit_length() + 12*(int(b*t)+1)
        lo, hi = scaled_form(data, 1/(Q*t), bits).endpoints()
        known, errors, left = {}, {}, []
        for r, u, sign in possible:
            if r not in known:
                known[r] = scaled_form(data, r*t, bits).endpoints()
            x, y = known[r]
            if sign < 0:
                x, y = -y, -x
            if (r, u) not in errors:
                errors[r, u] = r*t*sum(p*p*_tail2(p*r*t) for p in S if u % p == 0)
            e = errors[r, u]
            if u*hi >= x-e and u*lo <= y+e:
                left.append((r, u, sign))
        if log is not None:
            log.append(("lead", ratio(t), bits, len(left)))
        if not left:
            raise ArithmeticError("no possible leading term")
        if len(left) == 1:
            return left[0]
        possible = left
        t *= 2


def _decode(p, a):
    if abs(a) == p*p-1:
        return 1, a // (p*p-1)
    if a % (p-1) or abs(a) > p*(p-1):
        raise ArithmeticError("coefficient outside both local types")
    return 1, a // (p-1), p


def _next(data, active, u, sign, K, log):
    """Recover the factor for the smallest remaining active prime."""
    p = active[0]
    gap = min(p, active[1]-p) if len(active) > 1 else p
    # At multiples 2p,3p,... use sum j² v^(j-1) <= 5v for j>=2.
    # At multiples of q > p use sum j² v^(j-1) <= 2 for j>=1.
    cost = 5*p*p + 2*sum(q*q for q in active[1:])
    tau = (7+(8*cost).bit_length())//8
    t = F(tau, gap)
    bits = 16 + (u*p).bit_length() + 10*(1+int(p*t))
    while True:
        a, b = scaled_form(data, 1/(K*t), bits).endpoints()
        c, d = scaled_form(data, t, bits).endpoints()
        if sign < 0:
            a, b = -b, -a
        lo, hi = (u*a-d)/t, (u*b-c)/t
        g = Grid(bits+10)
        v = g.exp_neg(g.scale(g.pi, 2*p*t))
        if v.low > 0:
            vv = (F(v.low, g.unit), F(v.high, g.unit))
            ratios = [x/y for x in (lo, hi) for y in vv]
            lower, upper = min(ratios)-F(1,8), max(ratios)+F(1,8)
            integer = -((-lower)//1)
            if integer > upper//1:
                raise ArithmeticError("local interval contains no integer")
            if integer == upper//1:
                if log is not None:
                    log.append(("local", p, ratio(t), bits, integer))
                return _decode(p, integer)
        bits *= 2


def recover(data: GoodTraces, *, log=None) -> Profile:
    """Recover all local factors from the retained coefficients and a bound."""
    S, Q = data.omitted, level(data)
    r, u, sign = _lead(data, S, Q, log)
    K = Q // r
    local = {p: (1,) for p in S if u % p}
    active = [p for p in S if u % p == 0]
    if log is not None:
        log.append(("leading", r, u, sign))
    while active:
        p = active[0]
        poly = _next(Series(data, local), active, u, sign, K, log)
        local[p] = poly
        sign *= 1 if poly[-1] > 0 else -1
        K //= p**(len(poly)-1)
        u //= p
        active.pop(0)
    return Profile(K, sign, dict(sorted(local.items())))


class Extraction(NamedTuple):
    exponent: int
    length: int
    cutoff: int
    scale: F


def extraction(data: GoodTraces) -> Extraction:
    """Finite reconstruction with a predetermined good-coefficient cutoff."""
    S, Q = data.omitted, level(data)
    R = prod(S)
    if Q <= 0 or Q % R**2:
        raise ValueError("Q must be a positive multiple of the radical squared")
    length = Q // R**2 * max(S, default=1)
    exponent = (64*R*(length+1)**2).bit_length()
    # t = b log(2)/(2π) lies in (b/16,b/8).
    scale = F(256*R, Q*exponent**2)
    cutoff = _cutoff(F(48,Q*exponent), scale, exponent*length+4)
    return Extraction(exponent, length, cutoff, scale)


def packed(data: GoodTraces, *, log=None) -> Profile:
    """Recover the missing local data from a single transformed evaluation."""
    S, Q = data.omitted, level(data)
    R = prod(S)
    b, L, cutoff, _ = extraction(data)
    c = data.coefficients(cutoff)
    shift = b*L
    bits = shift+40+4*cutoff.bit_length()+R.bit_length()
    while True:
        g = Grid(bits)
        t = g.mul(g.log_two.times(b), g.reciprocal(g.pi.times(2)))
        if t.low <= 0:
            bits *= 2
            continue
        a = g.reciprocal(t)
        z = g.exp_neg(g.mul(g.pi.times(2), a).over(Q))
        # R/(Q t²) times the finite exponential series.
        h = g.mul(g.mul(a,a), _series(g, c, z)).times(R).over(Q)
        n = 1 << (bits-shift)
        # Allow 1/16 for Fourier truncation, 1/16 for the base expansion.
        h = h.widen(n//8)
        value = -((-h.low)//n)
        if h.high//n == value:
            break
        bits *= 2
    T = 1 << b
    v = [0]*(L+1)
    for j in range(L, 0, -1):
        v[j] = ((value+T//2) % T)-T//2
        value = (value-v[j])//T
    if value or not any(v):
        raise ArithmeticError("invalid signed expansion")
    r = next(k for k, x in enumerate(v) if x)
    sign = 1 if v[r] > 0 else -1
    u, rest = divmod(r*R, abs(v[r]))
    if rest or not u or R % u or Q % r:
        raise ArithmeticError("invalid leading coefficient")
    K = Q // r
    local = {}
    if log is not None:
        log.append(("packed", b, L, cutoff, bits, r, u, sign))
    for p in S:
        if u % p:
            local[p] = (1,)
            continue
        a, rem = divmod(v[r*p], v[r])
        if rem:
            raise ArithmeticError("nonintegral normalized coefficient")
        poly = _decode(p, a)
        local[p] = poly
        K //= p**(len(poly)-1)
        sign *= 1 if poly[-1] > 0 else -1
    return Profile(K, sign, local)


def report(data: GoodTraces, *, single=False) -> dict:
    """Return the profile and the numerical decisions for reproduction."""
    log = []
    result = (packed if single else recover)(data, log=log)
    return {
        "method": "packed" if single else "adaptive",
        "omitted": list(data.omitted),
        "common_level": level(data),
        "conductor": result.conductor,
        "sign": result.sign,
        "inverse_euler": {decimal(p): list(poly) for p, poly in result.local.items()},
        "steps": [list(item) for item in log],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coefficients", nargs=5, metavar="a", help="a1 a2 a3 a4 a6")
    parser.add_argument("--omit", action="append", type=integer, default=[],
                        help="also omit the trace at this prime (repeatable)")
    parser.add_argument("--packed", action="store_true", help="use a single scaled evaluation")
    parser.add_argument("--cutoff", action="store_true", help="print only the packed parameters")
    args = parser.parse_args()
    try:
        data = Retained(Curve(*args.coefficients), omit=args.omit)
        if args.cutoff:
            plan = extraction(data)
            rec = dict(common_level=level(data), exponent=plan.exponent,
                       length=plan.length, cutoff=plan.cutoff)
        else:
            rec = report(data, single=args.packed)
        print(encode(rec), end="")
    except (ValueError, ArithmeticError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
