"""Mordell-Weil generators over Q from a certified rank and finite fibers.

Only Python's standard library and the package's exact arithmetic are used.
See generators.md for the descent, termination and saturation arguments.
The identity of a curve is represented by None. Public points refer to the
original input equation. Heights in the search use a reduced integral model.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import count, product
from math import comb, gcd, isqrt, lcm

from algorithms.euler import EulerData, discriminant
from algorithms.fibers import Curve, Point, _roots, _sqrt
from algorithms.rank import certificate as rank_certificate, verify as verify_rank


def _floor_root(value, degree: int) -> int:
    """Floor of a positive rational raised to 1/degree."""
    n = int(value)
    if n <= 1:
        return n
    lo, hi = 0, 1 << ((n.bit_length() + degree - 1) // degree)
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if mid**degree <= n:
            lo = mid
        else:
            hi = mid
    return lo


def _reduce_translation(model):
    """Put a1,a3 in {0,1} and a2 in {-1,0,1} by integral translations."""
    a1, a2, a3, a4, a6 = model
    s = -(a1 // 2)
    r = -((a2 - s*a1 - s*s + 1) // 3)
    t = -((a3 + r*a1) // 2)
    return (a1 + 2*s,
            a2 - s*a1 + 3*r - s*s,
            a3 + r*a1 + 2*t,
            a4 - s*a3 + 2*r*a2 - (t+r*s)*a1 + 3*r*r - 2*s*t,
            a6 + r*a4 + r*r*a2 + r**3 - t*a3 - r*t*a1 - t*t)


class _Model:
    """A reduced integral minimal equation and the point maps to/from it."""

    def __init__(self, curve: Curve):
        data = EulerData(curve)
        self.model = _reduce_translation(data.model)
        self.delta = data.discriminant
        self.bad_primes = data.bad_primes
        if discriminant(self.model) != self.delta:
            raise ArithmeticError("translation changed the discriminant")
        self.original = curve
        self.curve = reduced = Curve(*self.model)
        short_delta = -16 * (4*curve.a**3 + 27*curve.b**2)
        scale = _floor_root(short_delta // self.delta, 12)
        if scale**12 * self.delta != short_delta:
            raise ArithmeticError("invalid minimal-model scale")
        self.ratio = ratio = F(scale, reduced.scale)
        if curve.a != reduced.a * ratio**4 or curve.b != reduced.b * ratio**6:
            raise ArithmeticError("short models do not match")
        a1, a2, a3, a4, a6 = self.model
        b2 = a1*a1 + 4*a2
        b4 = a1*a3 + 2*a4
        b6 = a3*a3 + 4*a6
        self.b = (b2, b4, b6, (b2*b6 - b4*b4) // 4)

    def to_reduced(self, point: Point) -> Point:
        if point is None:
            return None
        x, y = self.original._to_short(point)
        return self.curve._from_short((x / self.ratio**2, y / self.ratio**3))

    def from_reduced(self, point: Point) -> Point:
        if point is None:
            return None
        x, y = self.curve._to_short(point)
        return self.original._from_short((x * self.ratio**2, y * self.ratio**3))

    def points(self, bound: int):
        """One of each +/- pair of affine points of x-height at most bound."""
        a1, _, a3, _, _ = self.model
        b2, b4, b6, _ = self.b
        for d in range(1, isqrt(bound) + 1):
            z = d*d
            for n in range(-bound, bound + 1):
                if gcd(n, d) != 1:
                    continue
                rhs = ((4*n + b2*z)*n + 2*b4*z*z)*n + b6*z**3
                if rhs < 0:
                    continue
                w = isqrt(rhs)
                if w*w == rhs:
                    yield F(n, z), F(w - d*(a1*n + a3*z), 2*d*z)

    def quartics(self):
        """Coefficients in ascending powers of X after setting Z=1."""
        b2, b4, b6, b8 = self.b
        return (-b8, -2*b6, -b4, 0, 1), (b6, 2*b4, b2, 4, 0)


def _bernstein(coeffs):
    """Twelve times the degree-four Bernstein coefficients on [-1,1]."""
    # x=2u-1. Convert ordinary powers of u by u^j=sum B_i^4 C(i,j)/C(4,j).
    power = [2**j * sum(coeffs[k] * comb(k, j) * (-1)**(k-j)
                        for k in range(j, 5)) for j in range(5)]
    return tuple(sum(power[j]*comb(i, j)*(12 // comb(4, j))
                     for j in range(i+1)) for i in range(5))


def _split_bernstein(poly):
    """Bisect an interval. Both new Bernstein vectors have scale 16 times larger."""
    left, right = [], []
    while poly:
        left.append(poly[0] << (len(poly)-1))
        right.append(poly[-1] << (len(poly)-1))
        poly = tuple(a+b for a, b in zip(poly, poly[1:]))
    return tuple(left), tuple(reversed(right))


def _arch_lower(m: _Model) -> F:
    """Positive lower bound on max(|F|,G) on max(|X|,|Z|)=1 with G>=0."""
    f, g = m.quartics()
    stack = [(_bernstein(f), _bernstein(g), 12),
             (_bernstein(f[::-1]), _bernstein(g[::-1]), 12)]
    lower = F(1)
    while stack:
        u, v, scale = stack.pop()
        fu, fv, gu, gv = min(u), max(u), min(v), max(v)
        if gv < 0:
            continue
        local = max(fu, -fv, gu, 0)
        if local * lower.denominator >= scale * lower.numerator:
            continue
        # Under bisection the spread tends to zero. The two homogeneous
        # quartics have no common zero, so this test eventually succeeds.
        if local and max(fv-fu, gv-gu) <= local:
            lower = F(local, scale)
            continue
        for a, b in zip(_split_bernstein(u), _split_bernstein(v)):
            stack.append((a, b, 16*scale))
    return lower


def _local_depth(model, p: int, e: int, budget: int) -> int:
    """Bound common divisibility of the two partials at a p-integral point.

    A point where both partials vanish modulo p^k gives residues modulo p^k
    where the Weierstrass equation vanishes modulo p^(2k). We can stop
    this optional refinement at any time and use the unconditional e//2.
    """
    limit = e // 2
    if not limit or not budget:
        return limit
    a1, a2, a3, a4, a6 = model

    def residual(x, y):
        f = ((x+a2)*x+a4)*x + a6 - (y+a1*x+a3)*y
        return f, 3*x*x + 2*a2*x + a4 - a1*y, -2*y - a1*x - a3

    candidates = [(0, 0)]
    q = 1
    for k in range(1, limit+1):
        new = []
        modulus = q*p
        for x, y in candidates:
            if k == 1 and p >= 5:
                # A singular short cubic is (u-r)^2(u+2r).
                s = (a1*a1 + 4*a2)*pow(12, -1, p) % p
                c = (a4 + a1*a3*pow(2, -1, p)) % p
                A = (c - 3*s*s) % p
                B = (a6 + a3*a3*pow(4, -1, p) - s*c + 2*s**3) % p
                r = (-3*B*pow(2*A, -1, p)) % p if A else 0
                u = (r-s) % p
                digits = [(u, (-(a1*u+a3)*pow(2, -1, p)) % p)]
            elif k > 1 and (det := -2*(6*x+2*a2)-a1*a1) % p:
                # Lift the gradient zero uniquely with its invertible Hessian.
                _, dx, dy = residual(x, y)
                h = pow(det, -1, p)
                u = (2*(dx//q) - a1*(dy//q))*h % p
                v = (-a1*(dx//q) - (6*x+2*a2)*(dy//q))*h % p
                digits = [(u, v)]
            elif p*p <= budget:
                digits = product(range(p), repeat=2)
            else:
                return limit
            for u, v in digits:
                if budget == 0:
                    return limit
                budget -= 1
                X, Y = x + u*q, y + v*q
                f, dx, dy = residual(X, Y)
                if dx % modulus == dy % modulus == f % (modulus*modulus) == 0:
                    new.append((X, Y))
        if not new:
            return k-1
        q, candidates = modulus, new
    return limit


def _height(point: Point) -> int:
    if point is None:
        return 1
    x = F(point[0])
    return max(abs(x.numerator), x.denominator)


def _quadratic_sup(a, b, c):
    """Maximum absolute value of aX²+bXZ+cZ² on max(|X|,|Z|)=1."""
    ans = abs(a+c) + abs(b)
    for u, v in ((a, c), (c, a)):
        if u and abs(b) <= 2*abs(u):
            ans = max(ans, abs(v - F(b*b, 4*u)))
    return ans


def _addition_bound(m: _Model, point: Point):
    """K such that H(P+R) H(P-R) <= K H(P)^2 for all P and fixed R."""
    if point is None:
        return 1
    b2, b4, b6, b8 = m.b
    U, W = point[0].numerator, point[0].denominator
    m0 = (abs(U)+W)**2
    m1 = _quadratic_sup(2*U*W, 2*U*U + b2*U*W + b4*W*W,
                        b4*U*W + b6*W*W)
    m2 = _quadratic_sup(U*U, -b4*U*W - b6*W*W, -b6*U*W - b8*W*W)
    return max(m0, m2, m1 + min(m0, m2))


@dataclass(frozen=True)
class HeightBounds:
    """Multiplicative x-height bounds, all on the reduced equation."""
    model: tuple
    discriminant: int
    local_depths: tuple
    arch_lower: F
    duplication_loss: F
    torsion_limit: int
    addition_constant: F
    generation_limit: int


def _bounds(m: _Model, representatives=(None,), local_budget=4096):
    if type(local_budget) is not int or local_budget < 0:
        raise ValueError("local_budget must be a nonnegative integer")
    depths = tuple((p, _local_depth(m.model, p, e, local_budget))
                   for p, e in m.bad_primes)
    D = 1
    for p, depth in depths:
        D *= p**(2*depth)
    gamma = _arch_lower(m)
    J = D / gamma
    K = F(max(_addition_bound(m, R) for R in representatives))
    return HeightBounds(m.model, m.delta, depths, gamma, J,
                        _floor_root(J, 3), K, _floor_root(J*J*K, 6))


def height_bounds(curve: Curve, representatives=(None,), *, local_budget=4096):
    """Compute height bounds. A generation limit requires all doubling classes."""
    m = _Model(curve)
    reps = tuple(m.to_reduced(P) for P in representatives)
    return _bounds(m, reps, local_budget)


def _mul(curve, point, k):
    """Integer multiplication by double-and-add."""
    if k < 0:
        point, k = curve.neg(point), -k
    answer = None
    while k:
        if k & 1:
            answer = curve.add(answer, point)
        k //= 2
        if k:
            point = curve.add(point, point)
    return answer


def _combine(curve, points, coefficients):
    value = None
    for p, c in zip(points, coefficients):
        if c:
            value = curve.add(value, _mul(curve, p, c))
    return value


def _torsion_multiple(m):
    """An annihilator from prime-to-p injectivity at six good primes."""
    data = EulerData(m.curve)
    samples = []
    for p in count(2):
        if any(p % i == 0 for i in range(2, isqrt(p)+1)) or m.delta % p == 0:
            continue
        samples.append((p, p+1-data.ap(p)))
        if len(samples) == 6:
            break
    # Each primary part injects at one or both of the first two primes.
    M = samples[0][1] * samples[1][1]
    for p, order in samples:
        n = M
        while n % p == 0:
            n //= p
        M = (M // n) * gcd(n, order)
    return M


def _point_key(p):
    return (0, 0, 0) if p is None else (_height(p), p[0], p[1])


def _x_multiples(m, t, modulus=None):
    """Homogeneous X([k]P),Z([k]P) evaluated at X(P)=t,Z(P)=1.

    The recursions use integral polynomials. Reduction of their coefficients
    modulo a good prime suffices for the denominator-divisibility tests.
    """
    b2, b4, b6, b8 = m.b
    cache = {1: (t, 1)}

    def multiple(n):
        if n in cache:
            return cache[n]
        x, z = multiple(n//2)
        if n % 2:
            u, v = multiple(n//2+1)
            h = x*v + u*z
            D = (x*v - u*z)**2
            N = 2*x*u*h + b2*x*u*z*v + b4*z*v*h + b6*z*z*v*v - t*D
        else:
            N = x**4 - b4*x*x*z*z - 2*b6*x*z**3 - b8*z**4
            D = z*(4*x**3 + b2*x*x*z + 2*b4*x*z*z + b6*z**3)
        if modulus:
            N, D = N % modulus, D % modulus
        cache[n] = N, D
        return N, D

    return multiple


def _interpolate(function, degree):
    """Recover an integral polynomial by exact finite differences."""
    row = [function(i) for i in range(degree+1)]
    coefficients, factorial = [], 1
    for i in range(degree+1):
        coefficient, remainder = divmod(row[0], factorial)
        if remainder:
            raise ArithmeticError("nonintegral Newton coefficient")
        coefficients.append(coefficient)
        factorial *= i+1
        row = [y-x for x, y in zip(row, row[1:])]
    # Horner evaluation in the falling-factorial basis.
    poly = [coefficients[-1]]
    for i in reversed(range(degree)):
        poly = [x-i*y for x, y in zip(poly + [coefficients[i]], [0] + poly)]
    return poly


def _odd_polynomial(m, odd):
    """For odd=2j+1, solve x([j]P)=x([j+1]P) at finite points."""
    def evaluate(t):
        multiple = _x_multiples(m, t)
        x, z = multiple(odd//2)
        u, v = multiple(odd//2+1)
        return x*v - u*z

    poly = _interpolate(evaluate, (odd**2-1)//2)
    if poly[0] != odd:
        raise ArithmeticError("odd division polynomial degree mismatch")
    return poly


def _torsion(m, bounds):
    E = m.curve
    M = _torsion_multiple(m)
    odd = M // (M & -M)
    points = {None}
    if 1 < odd <= 31:
        a1, _, a3, _, _ = m.model
        b2, b4, b6, _ = m.b
        for x in _roots(_odd_polynomial(m, odd)):
            w = _sqrt(((4*x+b2)*x + 2*b4)*x + b6)
            if w is not None:
                P = (x, (w-a1*x-a3)/2)
                if _mul(E, P, odd) is not None:
                    raise ArithmeticError("incorrect torsion polynomial root")
                points.update((P, E.neg(P)))
    elif odd > 31:
        # Avoid building a large polynomial. The height argument always works.
        for P in m.points(bounds.torsion_limit):
            if _mul(E, P, odd) is None:
                points.update((P, E.neg(P)))
    # Every torsion point doubles into the odd part within v_2(M) steps.
    for _ in range((M & -M).bit_length()-1):
        points.update(Q for P in tuple(points) for Q in E.halves(P))
    if M % len(points):
        raise ArithmeticError("invalid torsion order")
    return tuple(sorted(points, key=_point_key))


def torsion_points(curve: Curve, *, local_budget=4096):
    """All rational torsion points, without a rank computation."""
    model = _Model(curve)
    bounds = _bounds(model, local_budget=local_budget)
    return tuple(model.from_reduced(P) for P in _torsion(model, bounds))


def _torsion_basis(E, points):
    """Return cyclic factors and the coordinate table of a rank-at-most-two group."""
    if len(points) == 1:
        return (), (), {None: ()}
    multiples = {}
    for p in points[1:]:
        q, seq = p, [None]
        while q is not None:
            seq.append(q)
            q = E.add(q, p)
        if len(seq) == len(points):
            return (p,), (len(seq),), {r: (i,) for i, r in enumerate(seq)}
        multiples[p] = seq
    for P, left in multiples.items():
        for Q, right in multiples.items():
            if len(right) % len(left) or len(left)*len(right) != len(points):
                continue
            table = {E.add(p, q): (i, j)
                     for i, p in enumerate(left) for j, q in enumerate(right)}
            if len(table) == len(points):
                return (P, Q), (len(left), len(right)), table
    raise ArithmeticError("torsion decomposition failed")


def _torsion_classes(E, torsion):
    twice = {E.add(p, p) for p in torsion}
    seen, table = set(), []
    for p in torsion:
        if p not in seen:
            table.append((p, ()))
            seen.update(E.add(p, q) for q in twice)
    return table


def _extend_classes(E, table, point, model=None):
    """Add one free mod-2 generator. Each row records exact free coefficients."""
    added = []
    for q, exps in table:
        plus, sign = E.add(q, point), 1
        if model is not None:
            minus = E.add(q, E.neg(point))
            if _addition_bound(model, minus) < _addition_bound(model, plus):
                plus, sign = minus, -1
        added.append((plus, exps + (sign,)))
    return [(q, exps + (0,)) for q, exps in table] + added


def _class_table(E, torsion, basis, model=None):
    table = _torsion_classes(E, torsion)
    for b in basis:
        table = _extend_classes(E, table, b, model)
    return table


def _initial_basis(m, torsion, rank, witnesses):
    """Find rank independent free classes, using small points if needed."""
    E = m.curve
    basis = []
    table = _torsion_classes(E, torsion)
    if not rank:
        return basis, table

    def candidates():
        yield from witnesses
        h = 1
        while True:
            for p in m.points(h):
                if _height(p) > h//2:
                    yield p
            h *= 2

    for p in candidates():
        if not any(E.halves(E.add(p, q)) for q, _ in table):
            basis.append(p)
            table = _extend_classes(E, table, p, m)
            if len(basis) == rank:
                return basis, table


def _reconstruct(residue, modulus):
    """A rational approximation to a residue, eventually exact for fixed a/b."""
    r, s = modulus, residue % modulus
    u, v = 0, 1
    while s*s > modulus:
        q, new = divmod(r, s)
        r, s = s, new
        u, v = v, u-q*v
    return F(s, v)


def _coordinates(E, torsion, basis, table, point, *, complete):
    """Write mP = sum(n_i B_i) + T. If complete, m=1 suffices."""
    if point in torsion:
        return 1, (0,)*len(basis), point
    if not basis:
        raise ValueError("a nontorsion point contradicts the supplied rank")
    Q, modulus, residues = point, 1, [0]*len(basis)
    tested = set()
    while True:
        for R, digits in table:
            halves = E.halves(E.add(Q, E.neg(R)))
            if halves:
                Q = halves[0]
                for i, d in enumerate(digits):
                    residues[i] += d*modulus
                break
        else:
            raise ArithmeticError("the class table misses a doubling class")
        modulus *= 2
        if complete:
            m = 1
            nums = tuple((r + modulus//2) % modulus - modulus//2 for r in residues)
        else:
            coeffs = tuple(_reconstruct(r, modulus) for r in residues)
            m = lcm(*(c.denominator for c in coeffs))
            if m % 2 == 0 or m*m > modulus:
                continue
            nums = tuple(int(c*m) for c in coeffs)
            if any(n*n > modulus for n in nums):
                continue
        if (m, nums) in tested:
            continue
        tested.add((m, nums))
        remainder = E.add(_mul(E, point, m), E.neg(_combine(E, basis, nums)))
        if remainder in torsion:
            return m, nums, remainder


def _bezout(a, b):
    """Return g,s,t with g=gcd(a,b)=s*a+t*b."""
    x, y, u, v = 1, 0, 0, 1
    while b:
        q, r = divmod(a, b)
        a, b = b, r
        x, y, u, v = u, v, x-q*u, y-q*v
    return (a, x, y) if a >= 0 else (-a, -x, -y)


def _enlarge(E, torsion, basis, P, m, nums):
    """Exchange the primitive relation for a basis of the larger subgroup."""
    a, A, result = -m, P, []
    for b, B in zip(nums, basis):
        g, s, t = _bezout(a, b)
        result.append(_combine(E, (A, B), (-t, s)))
        A = _combine(E, (A, B), (a//g, b//g))
        a = g
    if a != 1 or A not in torsion:
        raise ArithmeticError("nonprimitive relation")
    return result


def _floor_log2(q):
    e = q.numerator.bit_length() - q.denominator.bit_length()
    if (q.numerator << max(0, -e)) < (q.denominator << max(0, e)):
        e -= 1
    return e


def _primes(bound):
    for n in range(2, bound+1):
        if all(n % d for d in range(2, isqrt(n)+1)):
            yield n


@dataclass(frozen=True)
class IndexBound:
    """Bounds use the full x-height with base-2 logarithms."""
    multiplier: int
    good_primes: tuple
    lower: F
    upper: tuple
    index_limit: int


def _index_bound(m, basis, bounds, data):
    """Lower bound nonzero canonical heights and bound the lattice index."""
    full_two = len(m.curve.two_torsion()) == 4
    products = [1]*257
    orders = []
    for p in _primes(257):
        if m.delta % p:
            n = p + 1 - data.ap(p)
            if full_two and p != 2:
                # Full 2-torsion rules out a cyclic 2-primary part.
                n //= 2
            orders.append((p, n))
            for i in range(n, len(products), n):
                products[i] *= p
    lower, n = max((F(_floor_log2(P**6 / bounds.duplication_loss), 3*i*i), i)
                   for i, P in enumerate(products) if i)
    if lower <= 0:
        return None
    primes = tuple(p for p, order in orders if n % order == 0)
    C = max(sum(map(abs, row)) for row in m.quartics())
    upper = []
    for P in basis:
        doubled = _mul(m.curve, P, 4)
        value = _height(doubled)**3 * C
        upper.append(F((value-1).bit_length(), 3*16))
    # Unit ball volume recurrence V_r=2*pi*V_(r-2)/r with pi>3.
    r = len(basis)
    volume = F(2 if r%2 else 1)
    for i in range(2+r%2, r+1, 2):
        volume *= F(6, i)
    squared = 4**r / (volume*volume * lower**r)
    for u in upper:
        squared *= u
    return IndexBound(n, primes, lower, tuple(upper), _floor_root(squared, 2))


def _directions(rank, ell):
    """One integer representative of every free projective direction mod ell."""
    if rank == 2:
        yield 0, 1
        for x in range(ell):
            q = _reconstruct(x, ell)
            yield q.denominator, q.numerator
    else:
        for j in range(rank):
            for tail in product(range(-(ell//2), ell//2+1), repeat=rank-j-1):
                yield (0,)*j + (1,) + tail


def _torsion_mod(E, torsion, ell):
    if len(torsion) % ell:
        return [None]
    multiples = {_mul(E, p, ell) for p in torsion}
    seen, reps = set(), []
    for p in torsion:
        if p not in seen:
            reps.append(p)
            seen.update(E.add(p, q) for q in multiples)
    return reps


def _possible_mod_prime(m, P, p, k):
    """A necessary condition for [k]P to reduce to the identity at p."""
    x = P[0]
    if x.denominator % p == 0:
        return True
    t = (x.numerator * pow(x.denominator, -1, p)) % p
    return _x_multiples(m, t, p)(k)[1] == 0


def _division_point(m, ell, P):
    """Find a rational Q with ell*Q=P, or None. Here P is nontorsion."""
    X, Z = P[0].numerator, P[0].denominator

    def evaluate(t):
        u, v = _x_multiples(m, t)(ell)
        return Z*u - X*v

    poly = _interpolate(evaluate, ell*ell)
    if poly[0] != Z:
        raise ArithmeticError("division fiber degree mismatch")
    a1, _, a3, _, _ = m.model
    b2, b4, b6, _ = m.b
    for x in _roots(poly):
        w = _sqrt(((4*x+b2)*x + 2*b4)*x + b6)
        if w is not None:
            for sign in (-1, 1):
                Q = x, (sign*w-a1*x-a3)/2
                if _mul(m.curve, Q, ell) == P:
                    return Q
    return None


@dataclass(frozen=True)
class IndexProof:
    bound: IndexBound
    last_prime: int
    exact_fibers: tuple


def _index_step(m, torsion, basis, bounds, data):
    """Return (proof,None), (None,enlarged basis data), or (None,None).

    This optional shortcut has a fixed work budget. Exceeding it always
    falls back to the finite height search. No budget is a mathematical
    assumption or a criterion that a subgroup is saturated.
    """
    bound = _index_bound(m, basis, bounds, data)
    if bound is None or bound.index_limit > 512:
        return None, None
    E = m.curve
    shifts_by_prime = {ell: _torsion_mod(E, torsion, ell)
                       for ell in _primes(bound.index_limit) if ell != 2}
    count_directions = sum(len(shifts)*(ell**len(basis)-1)//(ell-1)
                           for ell, shifts in shifts_by_prime.items())
    if count_directions > 2048:
        return None, None
    active = {}
    for ell, shifts in shifts_by_prime.items():
        active[ell] = []
        for nums in _directions(len(basis), ell):
            P = _combine(E, basis, nums)
            active[ell].extend((E.add(P, T), nums) for T in shifts)
    last = 1
    exact = []
    for p in _primes(200 + 48*bound.index_limit):
        if not active:
            break
        if m.delta % p == 0:
            continue
        last = p
        order = p+1-data.ap(p)
        for ell in tuple(active):
            if order % ell:
                continue
            possible = [(P, nums) for P, nums in active[ell]
                        if _possible_mod_prime(m, P, p, order//ell)]
            if not possible:
                del active[ell]
            else:
                active[ell] = possible
        if p >= 211 and all(ell <= 7 for ell in active):
            break
    if any(ell > 7 for ell in active):
        return None, None
    for ell, rows in active.items():
        for P, nums in rows:
            Q = _division_point(m, ell, P)
            if Q is not None:
                return None, (ell, _enlarge(E, torsion, basis, Q, ell, nums))
            exact.append((ell, nums, P))
    return IndexProof(bound, last, tuple(exact)), None



def _lin(a, X, b, Y):
    return tuple(a*x + b*y for x, y in zip(X, Y))


def _eliminate(columns, target):
    """Integer column elimination with witnesses, integral kernel and pivots."""
    n = len(columns)
    d = len(target)
    vectors = [tuple(col) + tuple(int(i == j) for i in range(n))
               for j, col in enumerate(columns)]
    remainder = tuple(target) + (0,)*n
    pivots = []
    for i in range(d):
        pivot, rest = None, []
        for v in vectors:
            if not v[i]:
                rest.append(v)
            elif pivot is None:
                pivot = v
            else:
                a, b = pivot[i], v[i]
                g, s, t = _bezout(a, b)
                rest.append(_lin(-b//g, pivot, a//g, v))
                pivot = _lin(s, pivot, t, v)
        vectors = rest
        if pivot is None:
            if remainder[i]:
                return None
        else:
            q, r = divmod(remainder[i], pivot[i])
            if r:
                return None
            remainder = _lin(1, remainder, -q, pivot)
            pivots.append(abs(pivot[i]))
    solution = tuple(-c for c in remainder[d:])
    return solution, tuple(v[d:] for v in vectors), tuple(pivots)


def _orthogonal(vectors, ambient_dimension):
    cols = [tuple(v[i] for v in vectors) for i in range(ambient_dimension)]
    return _eliminate(cols, (0,)*len(vectors))[1]


@dataclass(frozen=True)
class Saturation:
    """Generators of {P: some positive multiple belongs to the input subgroup}."""
    free_generators: tuple
    torsion_generators: tuple
    index: int


class MordellWeilGroup:
    """A Z-basis of the free quotient and cyclic generators of the torsion.

    Coordinate order is free first, then torsion in invariant factor order.
    The torsion coordinates lie in [0,order). All points, generators and
    coordinates on this public interface refer to the input equation.
    """

    def __init__(self, model, free, torsion, bounds, index, representatives, proof):
        self.curve = model.original
        self.rank = len(free)
        self.free_generators = tuple(model.from_reduced(P) for P in free)
        self.torsion = tuple(model.from_reduced(P) for P in torsion)
        self.bounds, self.initial_index = bounds, index
        self.index_proof = proof
        self.descent_representatives = tuple(model.from_reduced(P) for P in representatives)
        self.torsion_generators, self.torsion_orders, self._torsion_coords = (
            _torsion_basis(self.curve, self.torsion))
        self.generators = self.free_generators + self.torsion_generators
        self._table = _class_table(self.curve, self.torsion, self.free_generators)

    def point(self, coordinates):
        coeffs = tuple(coordinates)
        if len(coeffs) != len(self.generators) or any(type(k) is not int for k in coeffs):
            raise ValueError("wrong number or type of coordinates")
        return _combine(self.curve, self.generators, coeffs)

    def coordinates(self, P):
        Q = self.curve._from_short(self.curve._to_short(P))
        m, nums, tors = _coordinates(self.curve, self._torsion_coords,
                                    self.free_generators, self._table, Q, complete=True)
        return nums + self._torsion_coords[tors]

    def _torsion_relations(self, rank):
        return [(0,)*rank + tuple(t if i == j else 0
                                  for i in range(len(self.torsion_orders)))
                for j, t in enumerate(self.torsion_orders)]

    def relation(self, P, generators):
        """Express P in the subgroup generators, or return None if impossible."""
        columns = [self.coordinates(q) for q in generators]
        size = len(columns)
        result = _eliminate(columns + self._torsion_relations(self.rank),
                            self.coordinates(P))
        return None if result is None else result[0][:size]

    def contains(self, P, generators):
        return self.relation(P, generators) is not None

    def saturate(self, generators):
        """Return a basis for the saturation and the exact finite index in it."""
        coords = [self.coordinates(q) for q in generators]
        free = [c[:self.rank] for c in coords]
        orth = _orthogonal(free, self.rank)
        sat = _orthogonal(orth, self.rank)
        points = tuple(_combine(self.curve, self.free_generators, v) for v in sat)
        columns = [_eliminate(sat, c[:self.rank])[0] + c[self.rank:] for c in coords]
        columns += self._torsion_relations(len(sat))
        d = len(sat) + len(self.torsion_orders)
        pivots = _eliminate(columns, (0,)*d)[2]
        if len(pivots) != d:
            raise ArithmeticError("saturation rank mismatch")
        index = 1
        for t in pivots:
            index *= t
        return Saturation(points, self.torsion_generators, index)


def from_known_rank(curve: Curve, rank: int, witnesses=(), *, local_budget=4096):
    """Compute the group given the true rank as an explicit input promise.

    An incorrect rank can give a wrong answer or prevent termination.
    Use generators() for an end-to-end result including rank verification.
    """
    if type(rank) is not int or rank < 0:
        raise ValueError("a nonnegative rank is required")
    model = _Model(curve)
    E = model.curve
    bounds = _bounds(model, local_budget=local_budget)
    torsion = _torsion(model, bounds)
    basis, table = _initial_basis(model, torsion, rank,
                                  (model.to_reduced(P) for P in witnesses))
    reps = tuple(P for P, _ in table)
    bounds = _bounds(model, reps, local_budget)
    index, proof = 1, None
    if rank and bounds.generation_limit > 256:
        data = EulerData(E)
        while True:
            proof, enlargement = _index_step(model, torsion, basis, bounds, data)
            if enlargement is None:
                break
            factor, basis = enlargement
            index *= factor
            table = _class_table(E, torsion, basis, model)
    if rank and proof is None:
        for P in model.points(bounds.generation_limit):
            if P in torsion or P in basis:
                continue
            m, nums, _ = _coordinates(E, torsion, basis, table, P, complete=False)
            if m != 1:
                index *= m
                basis = _enlarge(E, torsion, basis, P, m, nums)
                table = _class_table(E, torsion, basis, model)
    return MordellWeilGroup(model, basis, torsion, bounds, index, reps, proof)


def generators(curve: Curve, record=None, *, local_budget=4096):
    """Compute the complete group using the verified rank search over Q."""
    if record is None:
        record = rank_certificate(curve)
    rank = verify_rank(curve, record)
    return from_known_rank(curve, rank, record["independent_mod_two"],
                           local_budget=local_budget)
