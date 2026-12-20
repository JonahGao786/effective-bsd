"""Exact dyadic enclosures of L(E_d,1) from the two Gaussian lattice sums.

The interval code and its mathematical justification are described in
references/lattice.md. The implementation uses no Tunnell counts,
conductor or root number and never compares inexact floating-point values.
"""
from __future__ import annotations

from collections import defaultdict
from math import isqrt

from .analytic import Bound
from .enclosure import Grid, ZERO


def _jacobi(a, b):
    """Standard Jacobi symbol with b positive and odd."""
    sign = 1
    a %= b
    while a:
        while not a % 2:
            a //= 2
            if b % 8 in (3, 5):
                sign = -sign
        if a % 4 == b % 4 == 3:
            sign = -sign
        a, b = b % a, a
    return sign if b == 1 else 0


def _weight(i, j, e, even):
    units = {(1, 0): (1, 0), (3, 2): (1, 0),
             (3, 0): (-1, 0), (1, 2): (-1, 0),
             (0, 3): (0, 1), (2, 1): (0, 1),
             (0, 1): (0, -1), (2, 3): (0, -1)}
    a, b = units.get((i % 4, j % 4), (0, 0))
    if not (a or b):
        return 0, 0
    n = i*i+j*j
    c = _jacobi(n, e)
    if even and n % 8 == 5:
        c = -c
    return a*c, b*c


def _phase(g, r, m):
    """Enclose exp(2 pi i r / m) using Taylor remainders on [0,4]."""
    r %= m
    if not r:
        return g.one, ZERO
    if 2*r > m:
        real, imag = _phase(g, m-r, m)
        return real, -imag
    if 2*r == m:
        return -g.one, ZERO
    x = g.pi.times(2*r).over(m)
    re, im, term = g.one, ZERO, g.one
    n, factorial, fourpower = 0, 1, 1
    # Both tails after degree n-1 have magnitude at most 4**n / n!.
    while True:
        n += 1
        factorial *= n
        fourpower *= 4
        if g.unit * fourpower <= factorial:
            return re.widen(1), im.widen(1)
        term = g.mul(term, x).over(n)
        if n % 4 == 0:
            re += term
        elif n % 4 == 1:
            im += term
        elif n % 4 == 2:
            re -= term
        else:
            im -= term


def _coefficients(d, b):
    """Integer coefficients for a square of radius b in each lattice."""
    even = d % 2 == 0
    e = d // 2 if even else d
    m = 4*e
    primal, dual = defaultdict(int), defaultdict(int)
    for i in range(m):
        for j in range(m):
            u, v = _weight(i, j, e, even)
            if not (u or v):
                continue
            for a in range(-b, b+1):
                x = m*a+i
                for t in range(-b, b+1):
                    y = m*t+j
                    n = x*x+y*y
                    if n:
                        # Re ((u+iv)(x+iy)).
                        primal[n] += u*x-v*y
                    k = a*a+t*t
                    if k:
                        # Re (-i (u+iv)(a+it) exp(2 pi i r/m)).
                        r = (i*a+j*t) % m
                        dual[k, r, 0] += u*t+v*a
                        dual[k, r, 1] += u*a-v*t
    return m, primal, dual


def _evaluate(g, m, primal, dual):
    value = ZERO
    for n, c in primal.items():
        if c:
            w = g.exp_neg(g.pi.times(n).over(m*m))
            value += w.times(c).over(4*n)
    phases = {}
    groups = defaultdict(lambda: ZERO)
    for (k, r, t), c in dual.items():
        if c:
            if r not in phases:
                phases[r] = _phase(g, r, m)
            groups[k] += phases[r][t].times(c)
    for k, coeff in groups.items():
        value += g.mul(g.exp_neg(g.pi.times(k)), coeff).over(4*m*k)
    return value


def central_value(d: int, h: int = 16) -> Bound:
    """Enclose the real L(E_d,1) with width <= 2**(-h), for d squarefree."""
    if type(d) is not int or d < 1 or any(d % (s*s) == 0 for s in range(2, isqrt(d)+1)):
        raise ValueError("positive squarefree d required")
    if type(h) is not int or h < 0:
        raise ValueError("nonnegative precision required")
    m = (4 if d % 2 else 2)*d
    # Tail <= 36 m(m+1) 2**(-2b^2). Reserve three guard bits for it.
    c = 36*m*(m+1)
    b = isqrt((h+3+c.bit_length())//2)+1
    _, primal, dual = _coefficients(d, b)
    bits = h+4*m.bit_length()+24
    while True:
        g = Grid(bits)
        value = _evaluate(g, m, primal, dual)
        tail = g.rational(c, 1 << (2*b*b))
        report = value.widen(tail.high).over(1 << (bits-h-6))
        if report.high-report.low <= 64:
            return Bound(report.low, report.high, h+6)
        bits *= 2
