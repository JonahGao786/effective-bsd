"""Certified functional equation and completed central derivatives over Q.

The interface takes EulerData from a nonsingular rational curve. In each
enclosure the degree and Fourier cutoff are finite functions of the requested
accuracy. Working precision is increased until the returned width is small
enough. See references/analytic.md for the proof.
"""
from __future__ import annotations

from fractions import Fraction as F
from math import isqrt
from typing import NamedTuple

from .enclosure import Grid, Interval, ZERO
from .euler import EulerData


class Bound(NamedTuple):
    """Closed interval [low/2**bits, high/2**bits]."""

    low: int
    high: int
    bits: int

    def excludes_zero(self):
        return self.low > 0 or self.high < 0

    def endpoints(self):
        return F(self.low, 1 << self.bits), F(self.high, 1 << self.bits)

    def disjoint(self, other):
        a, b = self.endpoints()
        c, d = other.endpoints()
        return b < c or d < a


def _ceil_sqrt(n):
    return isqrt(n - 1) + 1


def _nat(n):
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer")


def _finish(g, value, h):
    # Round to a fixed number of reported bits, independently of work size.
    report = h + 6
    rounded = value.over(1 << (g.bits - report))
    if rounded.high - rounded.low > 64:
        return None
    return Bound(rounded.low, rounded.high, report)


def _C(x):
    """Bound sum_(j>=0) (j+1)^2 exp(-x*j) for positive rational x."""
    q = F(1) / (1 + x)
    return (1 + q) / (1 - q)**3


def _small_after_shift(val, shift):
    """Check val <= 2**shift without forming an enormous power."""
    if shift < 0:
        return val.numerator << (-shift) <= val.denominator
    if shift >= val.numerator.bit_length():
        return True
    return val.numerator <= val.denominator << shift


def _cutoff(x, weight, h):
    """Bound the weighted tail after M terms by 2**(-h)."""
    constant = weight * _C(x)

    def enough(m):
        exponent = x.numerator * (m + 1) // x.denominator
        return _small_after_shift(constant * (m + 1)**2, exponent - h)

    hi = 1
    while not enough(hi):
        hi *= 2
    lo = 0
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if enough(mid):
            hi = mid
        else:
            lo = mid
    return hi


def _series(g, coeffs, q, divide_by_n=False):
    value = ZERO
    for n in range(len(coeffs) - 1, 0, -1):
        a = g.rational(coeffs[n], n if divide_by_n else 1)
        value = g.mul(q, value + a)
    return value


def scaled_form(data: EulerData, t: F, h: int):
    """Enclose g(t) = t sum a_n exp(-2*pi*n*t) to width <= 2**(-h)."""
    _nat(h)
    if type(t) not in (int, F) or t <= 0:
        raise ValueError("t must be positive and rational")
    t = F(t)
    m = _cutoff(6*t, t, h+4)
    coeffs = data.coefficients(m)
    bits = h + 40 + 3*m.bit_length() + t.numerator.bit_length()
    while True:
        grid = Grid(bits)
        q = grid.exp_neg(grid.scale(grid.pi, 2*t))
        enclosure = grid.scale(_series(grid, coeffs, q), t)
        answer = _finish(grid, enclosure.widen(1 << (bits-h-4)), h)
        if answer is not None:
            return answer
        bits *= 2


def fe_trial(data, pairs, t, h):
    """Keep all pairs consistent with one rigorous functional-equation test."""
    left = scaled_form(data, t, h)
    right = {}
    survivors = []
    for level, w in pairs:
        if level not in right:
            right[level] = scaled_form(data, F(1, level) / t, h)
        bound = right[level]
        if w == -1:
            bound = Bound(-bound.high, -bound.low, bound.bits)
        if not left.disjoint(bound):
            survivors.append((level, w))
    return tuple(survivors)


def functional_equation(data: EulerData, *, trace=None):
    """Return the conductor and root number without a local sign algorithm.

    'trace', when a list, receives the (t numerator, denominator, precision)
    of each trial, enough for a separate verification pass.
    """
    pairs = data.candidates
    if not pairs:
        raise ArithmeticError("empty conductor list")
    h = 16
    while True:
        top = max(n for n, _ in pairs)
        r = _ceil_sqrt(top)
        # Near the square-root scale the Fourier cutoffs are usually short.
        trials = [F(1, r), F(2, 3*r)]
        if h >= 64:
            # The values w*g(1/(N*t)) are pairwise distinct at this t.
            trials.append(F(2, top))
        for t in trials:
            pairs = fe_trial(data, pairs, t, h)
            if trace is not None:
                trace.append((t.numerator, t.denominator, h))
            if not pairs:
                raise ArithmeticError("inconsistent Euler data or enclosure")
            if len(pairs) == 1:
                return pairs[0]
        h *= 2


def _tail_blocks(b, k, h):
    """Choose B=2**blocks to bound 2*C(b)*int_B^inf t^k exp(-bt)."""
    constant = 2 * _C(b)
    blocks = 1
    while True:
        B = 1 << blocks
        # Compute exp(bB) times the integral by integration by parts.
        moment = F(1) / b
        for i in range(1, k+1):
            moment = (B**i + i * moment) / b
        if _small_after_shift(constant * moment, (B*b.numerator)//b.denominator - h):
            return blocks
        blocks += 1


def _plan(level, k, h):
    """A list of (i, Fourier cutoff, number of Taylor terms) for [2^i,2^(i+1)]."""
    b = F(6, _ceil_sqrt(level))
    blocks = _tail_blocks(b, k, h+5)
    target = h + 5 + (blocks-1).bit_length()
    plan = []
    for i in range(blocks):
        T = 1 << i
        m = _cutoff(b*T, 2*T*(i+1)**k, target)
        bound = 4*T*(i+2)**k*_C(b*T/2)
        degree = max(1, target + bound.numerator.bit_length()
                     - bound.denominator.bit_length() + 1)
        plan.append((i, m, degree))
    return plan


def _truncated_product(g, left, right, d):
    out = [ZERO] * d
    for i, a in enumerate(left):
        if a != ZERO:
            for j in range(min(len(right), d-i)):
                out[i+j] += g.mul(a, right[j])
    return out


def _log_power(g, i, k, d):
    """Taylor polynomial for log((3/2)*2**i*(1+v))**k."""
    base = [g.log_three_halves + g.log_two.times(i)]
    base.extend(g.rational(1 if j % 2 else -1, j) for j in range(1, d))
    answer = None
    while k:
        if k % 2:
            answer = base if answer is None else _truncated_product(g, answer, base, d)
        k //= 2
        if k:
            base = _truncated_product(g, base, base, d)
    return [g.one] if answer is None else answer


def _moment_series(g, coeffs, alpha, d):
    """Coefficients in v of sum a_n exp(-alpha*n*(1+v)), truncated at d."""
    q = g.exp_neg(alpha)
    qn = g.one
    low, high = [0]*d, [0]*d
    # Sum a_n q^n n^j without rounding the integer multiplications.
    for n in range(1, len(coeffs)):
        qn = g.mul(qn, q)
        if coeffs[n]:
            a, b = qn.times(coeffs[n])
            for j in range(d):
                low[j] += a
                high[j] += b
                a *= n
                b *= n
    result = []
    factor = g.one
    for j in range(d):
        result.append(g.mul(Interval(low[j], high[j]), factor))
        factor = -g.mul(factor, alpha).over(j+1)
    return result


def _block(g, coeffs, lam, i, k, d):
    """Twice the integrated Taylor polynomial on [2**i,2**(i+1)]."""
    T = 1 << i
    alpha = lam.times(3*T).over(2)
    f = _moment_series(g, coeffs, alpha, d)
    log = _log_power(g, i, k, d)
    value = ZERO
    for j in range(0, d, 2):
        total = ZERO
        for ell in range(min(len(log), j+1)):
            total += g.mul(f[j-ell], log[ell])
        value += total.over((j+1)*3**j)
    return value.times(2*T)


def _central_value(data, level, h):
    """Specialization for k=0 and positive sign, integrating term by term."""
    b = F(6, _ceil_sqrt(level))
    m = _cutoff(b, 2/b, h+4)
    coeffs = data.coefficients(m)
    bits = h + 48 + level.bit_length() + 3*m.bit_length()
    while True:
        g = Grid(bits)
        lam = g.mul(g.pi.times(2), g.inv_sqrt(level))
        if lam.low > 0:
            s = _series(g, coeffs, g.exp_neg(lam), True)
            value = g.mul(g.reciprocal(lam), s).times(2)
            result = _finish(g, value.widen(1 << (bits-h-4)), h)
            if result is not None:
                return result
        bits *= 2


def derivative(data: EulerData, level: int, sign: int, k: int, h: int = 16):
    """Enclose the k-th derivative of the completed L-function at 1.

    level and sign must be the true functional-equation parameters, as
    established by functional_equation. The interval width is <= 2**(-h).
    """
    _nat(k)
    _nat(h)
    if type(level) is not int or type(sign) is not int or (level, sign) not in data.candidates:
        raise ValueError("invalid signed level")
    if sign * (-1)**k == -1:
        return Bound(0, 0, h+6)
    if k == 0:
        return _central_value(data, level, h)
    plan = _plan(level, k, h)
    all_coeffs = data.coefficients(max(m for _, m, _ in plan))
    # The precision guess affects speed only. Check the width on every pass.
    size = max(d for _, _, d in plan)
    bits = h + 48 + 4 * size + 2 * level.bit_length()
    while True:
        g = Grid(bits)
        lam = g.mul(g.pi.times(2), g.inv_sqrt(level))
        value = ZERO
        for i, m, d in plan:
            value += _block(g, all_coeffs[:m+1], lam, i, k, d)
        # The infinite tail, Fourier cutoffs and all Taylor remainders
        # contribute at most 2**(-h-5) absolute error each.
        result = _finish(g, value.widen(3 << (bits-h-5)), h)
        if result is not None:
            return result
        bits *= 2
