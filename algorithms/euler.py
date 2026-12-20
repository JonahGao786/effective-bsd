"""Finite local data for a rational elliptic curve, using only integer arithmetic.

Pass an algorithms.fibers.Curve to EulerData. The signed candidates include
the true pair (conductor, root number). Distinguishing it requires the
functional-equation check. No root-number or Tate-algorithm routine is used.
"""
from __future__ import annotations

from functools import lru_cache
from math import gcd, isqrt
from typing import Tuple

Model = Tuple[int, int, int, int, int]


def _factor(n: int):
    """Trial division of a positive integer."""
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            yield p, e
        p = 3 if p == 2 else p + 2
    if n > 1:
        yield n, 1


def _check_prime(p: int) -> None:
    if (type(p) is not int or p < 2 or
            any(p % d == 0 for d in range(2, isqrt(p) + 1))):
        raise ValueError("expected a prime")


def _invariants(model: Model) -> Tuple[int, int, int]:
    a1, a2, a3, a4, a6 = model
    return a1*a1 + 4*a2, a1*a3 + 2*a4, a3*a3 + 4*a6


def discriminant(model: Model) -> int:
    """Discriminant of an integral long Weierstrass equation."""
    b2, b4, b6 = _invariants(model)
    b8 = (b2*b6 - b4*b4) // 4
    return -(b2**2)*b8 - 8*b4**3 - 27*b6**2 + 9*b2*b4*b6


def _solutions(a: int, b: int, modulus: int):
    """All residues x in [0,modulus) satisfying a*x = b modulo modulus."""
    g = gcd(a, modulus)
    if b % g:
        return ()
    step = modulus // g
    x = ((b // g) * pow(a // g, -1, step)) % step if step > 1 else 0
    return range(x, modulus, step)


def _reduce_once(model: Model, p: int):
    """If possible, lower the discriminant valuation by exactly twelve.

    Substitute x=p²X+r and y=p³Y+p²sX+t. Integral translations in (X,Y)
    permit s mod p, r mod p², t mod p³. Solve the first three divisibility
    conditions successively instead of looping over all p^6 possibilities.
    """
    a1, a2, a3, a4, a6 = model
    for s in _solutions(2, -a1, p):
        for r in _solutions(3, s*a1 + s*s - a2, p**2):
            for t in _solutions(2, -a3 - r*a1, p**3):
                f4 = a4 - s*a3 + 2*r*a2 - (t+r*s)*a1 + 3*r*r - 2*s*t
                if f4 % p**4:
                    continue
                f6 = a6 + r*a4 + r*r*a2 + r**3 - t*a3 - r*t*a1 - t*t
                if f6 % p**6:
                    continue
                return ((a1 + 2*s) // p,
                        (a2 - s*a1 + 3*r - s*s) // p**2,
                        (a3 + r*a1 + 2*t) // p**3,
                        f4 // p**4,
                        f6 // p**6)
    return None


@lru_cache(maxsize=64)
def _minimal_data(a: int, b: int):
    model = (0, 0, 0, a, b)
    delta = discriminant(model)
    if not delta:
        raise ValueError("singular elliptic curve")
    bad = []
    reduction_scale = 1
    for p, exponent in _factor(abs(delta)):
        while exponent >= 12:
            smaller = _reduce_once(model, p)
            if smaller is None:
                break
            exponent -= 12
            reduction_scale *= p
            model = smaller
        if exponent:
            bad.append((p, exponent))
    return model, tuple(bad), reduction_scale


def minimal_model(curve) -> Model:
    """A global minimal equation over Q, starting from curve.a, curve.b."""
    return _minimal_data(curve.a, curve.b)[0]


def _trace(model: Model, delta: int, p: int) -> int:
    """p+1 minus the full point count of the reduced projective cubic."""
    a1, a2, a3, a4, a6 = model
    if p == 2:
        affine = sum((y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % 2 == 0
                     for x in (0, 1) for y in (0, 1))
        return 2 - affine
    b2, b4, b6 = _invariants(model)
    if p >= 5 and delta % p == 0:
        # For a singular short cubic (x-r)^2(x+2r), -c6=(12r)^3.
        # Its point count gives a_p = chi(3r) = chi(-c6), including a cusp.
        minus_c6 = (b2**3 - 36*b2*b4 + 216*b6) % p
        legendre = pow(minus_c6, (p - 1) // 2, p)
        return -1 if legendre == p - 1 else legendre
    # Completing the square: (2y+a1*x+a3)^2=4x^3+b2*x^2+2b4*x+b6.
    roots = bytearray(p)
    for z in range(p):
        roots[z*z % p] += 1
    B, C, D = b2 % p, (2*b4) % p, b6 % p
    affine = sum(roots[(((4*x+B)*x+C)*x+D) % p] for x in range(p))
    return p - affine  # The point at infinity contributes 1.


def point_count(model: Model, p: int) -> int:
    """Count all points, including any singular point and the point at infinity."""
    _check_prime(p)
    return p + 1 - _trace(model, discriminant(model), p)


class EulerData:
    """Exact Euler data with a finite set of signed conductor candidates.

    Attributes model and discriminant refer to a global minimal equation.
    bad_primes lists pairs (p, v_p(discriminant)). conductors contains
    candidate levels in ascending order, and candidates contains (N,sign).
    The coefficient table starts with a dummy a_0=0 and a_1=1.
    """

    def __init__(self, curve):
        self.model, self.bad_primes, self.reduction_scale = _minimal_data(curve.a, curve.b)
        self.discriminant = discriminant(self.model)
        self._ap = {}
        self._coeffs = [0, 1]
        levels = [1]
        for p, e in self.bad_primes:
            if self._prime_trace(p):
                exponents = (1,)  # multiplicative
            else:
                cap = 8 if p == 2 else 5 if p == 3 else 2
                exponents = range(2, min(e, cap) + 1)  # additive
            levels = [n * p**f for n in levels for f in exponents]
        self.conductors = tuple(sorted(levels))
        self.candidates = tuple((n, w) for n in self.conductors for w in (1, -1))

    def _prime_trace(self, p: int) -> int:
        if p not in self._ap:
            self._ap[p] = _trace(self.model, self.discriminant, p)
        return self._ap[p]

    def ap(self, p: int) -> int:
        """Dirichlet coefficient a_p at a prime p."""
        _check_prime(p)
        return self._prime_trace(p)

    def local_factor(self, p: int) -> Tuple[int, ...]:
        """Coefficients in ascending order of the local inverse Euler factor."""
        a = self.ap(p)
        if self.discriminant % p:
            return 1, -a, p
        return (1, -a) if a else (1,)

    def coefficients(self, limit: int):
        """Return [0,1,a_2,...,a_limit] for limit >= 1, or [0] for 0."""
        if type(limit) is not int or limit < 0:
            raise ValueError("limit must be a nonnegative integer")
        start = len(self._coeffs)
        if start <= limit:
            # Any prime divisor p of n suffices for a_n=a_p*a_(n/p)
            # minus p*a_(n/p²) when p is good and p² divides n.
            divisor = [0] * (limit + 1)
            for p in range(2, isqrt(limit) + 1):
                if not divisor[p]:
                    for n in range(p*p, limit + 1, p):
                        divisor[n] = p
            for n in range(start, limit + 1):
                p = divisor[n] or n
                q = n // p
                a = self._prime_trace(p) * self._coeffs[q]
                if q % p == 0 and self.discriminant % p:
                    a -= p * self._coeffs[q // p]
                self._coeffs.append(a)
        return self._coeffs[:limit + 1]


def signed_candidates(curve):
    return EulerData(curve).candidates


def conductor_candidates(curve):
    return EulerData(curve).conductors


def euler_coefficients(curve, limit: int):
    return EulerData(curve).coefficients(limit)
