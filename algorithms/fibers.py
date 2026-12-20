"""Exact rational group operations and elementary lower bounds on rank.

A point is an (x, y) pair on the *input* Weierstrass equation. None is the
point at infinity. Inputs may be integers, fractions, or rational strings.
Every finite stage terminates. Its lower bound need not be the exact rank.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, lcm
from typing import Iterator, Optional, Tuple

Point = Optional[Tuple[F, F]]


def _rat(x) -> F:
    if isinstance(x, bool) or not isinstance(x, (int, F, str)):
        raise TypeError("use an exact rational number or string")
    return F(x)


def _sqrt(x: F) -> Optional[F]:
    if x < 0:
        return None
    n, d = isqrt(x.numerator), isqrt(x.denominator)
    return F(n, d) if n * n == x.numerator and d * d == x.denominator else None


def _eval(coeffs, x):
    val = 0
    for c in coeffs:
        val = x * val + c
    return val


def _roots(coeffs) -> Iterator[F]:
    """Rational-root test for a squarefree integral polynomial, leading L>0.

    A rational root x has t=L*x integral. The monic polynomial for t has
    coefficients 1, a_1, L*a_2, ..., L^(d-1)*a_d, in descending order.
    Avoid trial division of the constant. Lift all simple roots modulo a
    suitable prime until the modulus exceeds twice the Cauchy root bound.
    Only finitely many primes divide the discriminant. A multiple root
    modulo a trial prime merely causes that prime to be skipped.
    """
    L, *tail = coeffs
    poly = [1] + [c * L**j for j, c in enumerate(tail)]
    deriv = [c * (len(tail) - i) for i, c in enumerate(poly[:-1])]
    bound = 1 + max(map(abs, poly[1:]))
    p = 1
    while True:
        p += 1
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        roots = [r for r in range(p) if _eval(poly, r) % p == 0]
        if all(_eval(deriv, r) % p for r in roots):
            break
    for r in roots:
        inverse = pow(_eval(deriv, r), -1, p)
        modulus = p
        while modulus <= 2 * bound:
            digit = (-(_eval(poly, r) // modulus) * inverse) % p
            r += digit * modulus
            modulus *= p
        if r > bound:
            r -= modulus
        if abs(r) <= bound and _eval(poly, r) == 0:
            yield F(r, L)


@dataclass(frozen=True)
class Curve:
    """The equation y²+a1*x*y+a3*y = x³+a2*x²+a4*x+a6 over Q."""

    a1: F = F(0)
    a2: F = F(0)
    a3: F = F(0)
    a4: F = F(0)
    a6: F = F(0)
    a: int = field(init=False, repr=False)
    b: int = field(init=False, repr=False)
    shift: F = field(init=False, repr=False)
    scale: int = field(init=False, repr=False)

    @classmethod
    def short(cls, a, b) -> Curve:
        return cls(0, 0, 0, a, b)

    def __post_init__(self):
        for name in ("a1", "a2", "a3", "a4", "a6"):
            object.__setattr__(self, name, _rat(getattr(self, name)))
        s = (self.a2 + self.a1**2 / 4) / 3
        t = self.a4 + self.a1 * self.a3 / 2
        A = t - 3 * s**2
        B = self.a6 + self.a3**2 / 4 - s * t + 2 * s**3
        d = lcm(A.denominator, B.denominator)
        # Often 2 and 3 appear to high powers from the coordinate change.
        for p in (2, 3):
            while d % p == 0:
                e = d // p
                if e**4 % A.denominator or e**6 % B.denominator:
                    break
                d = e
        a, b = int(A * d**4), int(B * d**6)
        if 4 * a**3 + 27 * b**2 == 0:
            raise ValueError("singular Weierstrass model")
        for name, value in (("shift", s), ("scale", d), ("a", a), ("b", b)):
            object.__setattr__(self, name, value)

    def _to_short(self, point) -> Point:
        """X=d²(x+s), Y=d³(y+(a1*x+a3)/2), with d=scale and s=shift."""
        if point is None:
            return None
        x, y = map(_rat, point)
        X = self.scale**2 * (x + self.shift)
        Y = self.scale**3 * (y + (self.a1 * x + self.a3) / 2)
        if Y * Y != X**3 + self.a * X + self.b:
            raise ValueError("point is off the curve")
        return X, Y

    def _from_short(self, point: Point) -> Point:
        if point is None:
            return None
        X, Y = point
        x = F(X, self.scale**2) - self.shift
        return x, F(Y, self.scale**3) - (self.a1 * x + self.a3) / 2

    def _sum(self, P: Point, Q: Point) -> Point:
        if P is None:
            return Q
        if Q is None:
            return P
        x, y = P
        u, v = Q
        if x == u and y == -v:
            return None
        slope = (3 * x**2 + self.a) / (2 * y) if x == u else (v - y) / (u - x)
        z = slope**2 - x - u
        return z, slope * (x - z) - y

    def add(self, P, Q) -> Point:
        """Return P+Q, validating both input points."""
        return self._from_short(self._sum(self._to_short(P), self._to_short(Q)))

    def neg(self, P) -> Point:
        Q = self._to_short(P)
        return self._from_short(None if Q is None else (Q[0], -Q[1]))

    @lru_cache(maxsize=4096)
    def _fiber(self, P: Point) -> Tuple[Point, ...]:
        a, b = self.a, self.b
        if P is None:
            return (None,) + tuple((x, F(0)) for x in _roots((1, 0, a, b)))
        x, y = P
        u, v = x.numerator, x.denominator
        # A nonzero point of order two has integral x. In this case the
        # quartic is (X² - 2*x*X - a - 2*x²)², so remove the square.
        if y == 0:
            coeffs = (1, -2 * u, -a - 2 * u**2)
        else:
            coeffs = (v, -4 * u, -2 * a * v, -8 * b * v - 4 * a * u,
                      a**2 * v - 4 * b * u)
        # In the latter case the four geometric halves have distinct
        # X-coordinates. Two sharing X would be opposites and force P=-P.
        result = []
        for X in _roots(coeffs):
            Y = _sqrt(X**3 + a * X + b)
            if Y is not None and Y != 0:
                for Z in (Y, -Y):
                    if self._sum((X, Z), (X, Z)) == P:
                        result.append((X, Z))
        return tuple(result)

    def halves(self, P) -> Tuple[Point, ...]:
        """List every rational Q satisfying 2Q=P."""
        return tuple(self._from_short(Q) for Q in self._fiber(self._to_short(P)))

    def two_torsion(self) -> Tuple[Point, ...]:
        """Return E(Q)[2], including the identity."""
        return self.halves(None)

    def _short_points(self, height: int) -> Iterator[Point]:
        if type(height) is not int or height < 0:
            raise ValueError("height must be a nonnegative integer")
        yield None
        # X=n/d² and Y=w/d³ in lowest terms on the integral short model.
        # Indeed a negative valuation of X forces 2*v(Y)=3*v(X).
        for d in range(1, isqrt(height) + 1):
            for n in range(-height, height + 1):
                if gcd(n, d) != 1:
                    continue
                rhs = n**3 + self.a * n * d**4 + self.b * d**6
                if rhs < 0:
                    continue
                w = isqrt(rhs)
                if w * w == rhs:
                    X, Y = F(n, d**2), F(w, d**3)
                    yield X, Y
                    if w:
                        yield X, -Y

    def points(self, height: int) -> Iterator[Point]:
        """Infinity and all points with integral-short-model x-height ≤ height."""
        for P in self._short_points(height):
            yield self._from_short(P)

    def representatives(self, height: int) -> Tuple[Point, ...]:
        """Return one representative for every class seen modulo 2E(Q)."""
        reps = []
        for P in self._short_points(height):
            if P is not None and P[1] < 0:  # P and -P have the same class.
                continue
            # P-Q belongs to 2E(Q) exactly when P+Q does.
            if not any(self._fiber(self._sum(P, Q)) for Q in reps):
                reps.append(P)
        return tuple(self._from_short(P) for P in reps)

    def rank_lower_bound(self, height: int) -> int:
        """Smallest nonnegative r with #classes_seen ≤ 2^r * #E(Q)[2]."""
        return lower_bound(len(self.representatives(height)), len(self.two_torsion()))


def lower_bound(classes: int, torsion: int) -> int:
    """Compute max(0, ceil(log₂(classes/torsion))) by integer arithmetic."""
    if (type(classes) is not int or classes < 1 or type(torsion) is not int
            or torsion not in (1, 2, 4)):
        raise ValueError("expected a positive class count and torsion count 1, 2, or 4")
    return ((classes - 1) // torsion).bit_length()


def main() -> None:
    parser = argparse.ArgumentParser(
        description=__doc__,
        usage="%(prog)s [--height H] a1 a2 a3 a4 a6",
        epilog="For negative fractions, use -- before the five coefficients.",
    )
    parser.add_argument("coefficients", nargs=5, metavar="a", help="a1 a2 a3 a4 a6")
    parser.add_argument("--height", type=int, default=20,
                        help="bound on the numerator and denominator of X in lowest terms")
    args = parser.parse_args()
    try:
        curve = Curve(*args.coefficients)
        reps = curve.representatives(args.height)
        t = len(curve.two_torsion())
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(f"Integral short model: A = {curve.a}, B = {curve.b}")
    print(f"Rational 2-torsion size: {t}")
    print(f"Distinct classes modulo 2 seen: {len(reps)}")
    for P in reps:
        print("O" if P is None else f"({P[0]}, {P[1]})")
    print(f"Rank lower bound: {lower_bound(len(reps), t)}")


if __name__ == "__main__":
    main()
