"""Certified full x-height and Mordell-Weil regulator over Q.

Conventions: hhat(P)=lim 4^(-j) log H(x([2^j]P)), using natural logs.
The pairing is polarized with a factor 1/2. The regulator of rank zero
is one. Returned endpoints are dyadic rationals, with width at most 2^-h.
"""

from __future__ import annotations

from fractions import Fraction as F

from algorithms.analytic import Bound
from algorithms.enclosure import Grid, Interval, ZERO
from algorithms.mordell_weil import _Model, _bounds, _floor_log2


def _log(grid, numerator, denominator=1):
    """Natural logarithm by binary scaling and the series for 2*atanh(t)."""
    if numerator <= 0 or denominator <= 0:
        raise ValueError("positive logarithm argument required")
    if numerator == denominator:
        return ZERO
    exponent = _floor_log2(F(numerator, denominator))
    a = numerator << max(0, -exponent)
    b = denominator << max(0, exponent)
    t = grid.rational(a-b, a+b)
    square = grid.mul(t, t)
    value, term = ZERO, t
    # 0<=t<=1/3. After n terms the doubled tail is <= (3/4)*9^(-n).
    for j in range((grid.bits+2)//3):
        value += term.over(2*j+1)
        term = grid.mul(term, square)
    return grid.log_two.times(exponent) + value.times(2).widen(1)


def _p_correction(m, X, Z, p, depth, terms):
    """Compute sum e_j*4^(terms-1-j) for the p-adic content of the quartics."""
    b2, b4, b6, b8 = m.b
    modulus = p**(2*depth*terms + 1)
    x, z, total = X % modulus, Z % modulus, 0
    for _ in range(terms):
        f = (x**4 - b4*x*x*z*z - 2*b6*x*z**3 - b8*z**4) % modulus
        g = (z*(4*x**3 + b2*x*x*z + 2*b4*x*z*z + b6*z**3)) % modulus
        e = 0
        while f % p == g % p == 0:
            e += 1
            if e > 2*depth:
                raise ArithmeticError("p-adic content exceeded its proven bound")
            f, g, modulus = f//p, g//p, modulus//p
        total, x, z = 4*total + e, f, g
    return total


def _arch_duplicate(grid, m, x, z):
    """Normalize the quartic image by its sup norm and enclose log of the norm."""
    b2, b4, b6, b8 = m.b
    x2, xz, z2 = grid.mul(x, x), grid.mul(x, z), grid.mul(z, z)
    a, b = grid.mul(x2, x2), grid.mul(x2, xz)
    c, d, e = grid.mul(x2, z2), grid.mul(xz, z2), grid.mul(z2, z2)
    f = a - c.times(b4) - d.times(2*b6) - e.times(b8)
    g = b.times(4) + c.times(b2) + d.times(2*b4) + e.times(b6)
    norm = Interval(max(0, f.low, -f.high, g.low), max(f.high, -f.low, g.high))
    if norm.low <= 0:
        return None
    lognorm = Interval(_log(grid, norm.low, grid.unit).low,
                       _log(grid, norm.high, grid.unit).high)
    inv = grid.reciprocal(norm)
    x, z = grid.mul(f, inv), grid.mul(g, inv)
    x = Interval(max(-grid.unit, x.low), min(grid.unit, x.high))
    z = Interval(max(0, z.low), min(grid.unit, z.high))
    if f.low >= g.high:
        x = grid.one
    elif -f.high >= g.high:
        x = -grid.one
    elif g.low >= max(f.high, -f.low):
        z = grid.one
    return x, z, lognorm


def _height_on_grid(grid, m, bounds, point, target):
    if point is None:
        return ZERO
    X, Z = point[0].numerator, point[0].denominator
    H = max(abs(X), Z)
    C = max(sum(map(abs, row)) for row in m.quartics())
    loss = bounds.duplication_loss
    B = max(C.bit_length(), _floor_log2(loss)+1)
    terms = 0
    # Absolute remaining error <= B/(3*4^terms).
    while 3 << (2*terms) < B << target:
        terms += 1
    x, z = grid.rational(X, H), grid.rational(Z, H)
    answer = _log(grid, H)
    for i in range(terms):
        result = _arch_duplicate(grid, m, x, z)
        if result is None:
            return None
        x, z, lognorm = result
        answer += lognorm.over(1 << (2*i+2))
    for p, depth in bounds.local_depths:
        if depth:
            weight = _p_correction(m, X, Z, p, depth, terms)
            if weight:
                answer -= _log(grid, p).times(weight).over(1 << (2*terms))
    units = 1 << (grid.bits-target)
    # A fixed truncation is finite. Forcing its rounding width to zero
    # separately prevents precision loss along long orbits from dominating.
    if answer.high - answer.low > 2*units:
        return None
    return answer.widen(units)


def _determinant(grid, entries):
    """Interval Schur complements of a positive definite Gram matrix."""
    m = [row[:] for row in entries]
    result = grid.one
    for i in range(len(m)):
        pivot = m[i][i]
        if pivot.low <= 0:
            return None
        result = grid.mul(result, pivot)
        inverse = grid.reciprocal(pivot)
        for j in range(i+1, len(m)):
            factor = grid.mul(m[j][i], inverse)
            for k in range(j, len(m)):
                value = m[j][k] - grid.mul(factor, m[i][k])
                m[j][k] = m[k][j] = value
    return result


def _enclose(curve, points, h, determinant):
    if type(h) is not int or h < 0:
        raise ValueError("accuracy must be a nonnegative integer")
    m = _Model(curve)
    bounds = _bounds(m)
    points = tuple(m.to_reduced(p) for p in points)
    target, bits = h+8, 2*h+64
    while True:
        grid = Grid(bits)
        heights = [_height_on_grid(grid, m, bounds, p, target) for p in points]
        if None in heights:
            bits *= 2
            continue
        if not determinant:
            value = heights[0]
        else:
            entries = [[ZERO]*len(points) for _ in points]
            valid = True
            for i, p in enumerate(points):
                entries[i][i] = heights[i]
                for j in range(i):
                    s = m.curve.add(p, points[j])
                    total = _height_on_grid(grid, m, bounds, s, target)
                    if total is None:
                        valid = False
                        break
                    pair = (total - heights[i] - heights[j]).over(2)
                    entries[i][j] = entries[j][i] = pair
                if not valid:
                    break
            if not valid:
                bits *= 2
                continue
            value = _determinant(grid, entries)
        if value is not None:
            reported = value.over(1 << (bits-h-6))
            if reported.high - reported.low <= 64:
                return Bound(reported.low, reported.high, h+6)
        # Increase the analytic truncation as well as the working precision.
        target *= 2
        bits *= 2


def canonical_height(curve, point, h=32):
    """Enclose the Néron-Tate height in the full x-height convention."""
    return _enclose(curve, (point,), h, determinant=False)


def regulator(group, h=32):
    """Enclose the regulator for the free generators of a MordellWeilGroup."""
    return _enclose(group.curve, group.free_generators, h, determinant=True)
