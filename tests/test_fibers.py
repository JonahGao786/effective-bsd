"""Independent checks of rational doubling fibers and rank lower bounds."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
from random import Random
import unittest

from algorithms.fibers import Curve, lower_bound


def direct_points(a, b, H):
    """Brute force reduced x=n/d. Do not assume that d is a square."""
    result = {None}
    for n in range(-H, H + 1):
        for d in range(1, H + 1):
            if gcd(n, d) != 1:
                continue
            x = F(n, d)
            t = x**3 + a * x + b
            if t >= 0:
                y = F(isqrt(t.numerator), isqrt(t.denominator))
                if y**2 == t:
                    result.update({(x, y), (x, -y)})
    return result


class FiberTests(unittest.TestCase):
    def test_exact_numerator_and_denominator(self):
        E = Curve.short(-36, 0)
        P = (12, 36)
        Q = (F(25, 4), F(-35, 8))
        self.assertEqual(E.add(P, P), Q)
        self.assertEqual(set(E.halves(Q)), {(-3, 9), (-2, -8), P, (18, -72)})
        self.assertEqual(E.halves(P), ())
        self.assertNotIn(Q, E.points(24))
        self.assertIn(Q, E.points(25))

    def test_two_torsion(self):
        E = Curve.short(-1, 0)
        expected = {None, (-1, 0), (0, 0), (1, 0)}
        self.assertEqual(set(E.two_torsion()), expected)
        self.assertEqual(set(E.representatives(1)), expected)
        self.assertEqual(E.rank_lower_bound(1), 0)
        for P in expected - {None}:
            self.assertEqual(E.halves(P), ())
            self.assertIsNone(E.add(P, P))

    def test_order_four(self):
        # The nonzero 2-torsion point is invisible in E(Q)/2E(Q).
        E = Curve.short(4, 0)
        self.assertEqual(set(E.two_torsion()), {None, (0, 0)})
        self.assertEqual(set(E.halves((0, 0))), {(2, 4), (2, -4)})
        self.assertEqual(E.representatives(1), (None,))
        self.assertEqual(len(E.representatives(2)), 2)
        self.assertEqual(E.rank_lower_bound(2), 0)

    def test_nonshort_order_four(self):
        E = Curve(1, -1, 1, -1, 0)
        self.assertEqual(E.neg((0, 0)), (0, -1))
        self.assertEqual(E.add((0, 0), (0, 0)), (1, -1))
        self.assertEqual(set(E.halves((1, -1))), {(0, 0), (0, -1)})
        self.assertEqual(set(E.two_torsion()), {None, (1, -1)})

    def test_general_equation(self):
        # The transformation X=x+1, Y=y+x+2 gives Y²=X³-36X.
        E = Curve(2, 2, 4, -37, -39)
        self.assertEqual((E.a, E.b), (-36, 0))
        self.assertEqual(E.neg((11, 23)), (11, -49))
        target = (F(21, 4), F(-93, 8))
        self.assertEqual(E.add((11, 23), (11, 23)), target)
        self.assertIn((11, 23), E.halves(target))
        self.assertEqual(len(E.representatives(20)), 8)
        self.assertEqual(E.rank_lower_bound(20), 1)

    def test_scalings(self):
        for u in (F(13), F(1, 5), F(17, 19), F(10**24)):
            with self.subTest(u=u):
                E = Curve.short(str(-36 * u**4), 0)
                P = (12 * u**2, 36 * u**3)
                target = (F(25, 4) * u**2, F(-35, 8) * u**3)
                self.assertEqual(E.add(P, P), target)
                self.assertEqual(len(E.two_torsion()), 4)
                self.assertIn(P, E.halves(target))
                self.assertEqual(len(E.halves(target)), 4)

    def test_direct_tangent_on_long_models(self):
        # Plant a point by solving for a6. Compute its double directly,
        # independently of the simplification of the Weierstrass equation.
        rng = Random(3901)
        for _ in range(500):
            a1, a2, a3, a4 = [F(rng.randint(-20, 20), rng.randint(1, 4))
                              for _ in range(4)]
            x, y = [F(rng.randint(-15, 15), rng.randint(1, 5)) for _ in range(2)]
            a6 = y**2 + a1*x*y + a3*y - x**3 - a2*x**2 - a4*x
            b2, b4, b6 = a1**2 + 4*a2, 2*a4 + a1*a3, a3**2 + 4*a6
            b8 = (b2*b6 - b4**2) / 4
            if -b2**2*b8 - 8*b4**3 - 27*b6**2 + 9*b2*b4*b6 == 0:
                continue
            E = Curve(a1, a2, a3, a4, a6)
            if 2*y + a1*x + a3 == 0:
                target = None
            else:
                slope = (3*x**2 + 2*a2*x + a4 - a1*y) / (2*y + a1*x + a3)
                u = slope**2 + a1*slope - a2 - 2*x
                target = u, -(slope + a1)*u - (y - slope*x) - a3
            self.assertEqual(E.add((x, y), (x, y)), target)
            halves = E.halves(target)
            self.assertIn((x, y), halves)
            self.assertEqual(len(halves), len(E.two_torsion()))
            self.assertTrue(all(E.add(Q, Q) == target for Q in halves))

    def test_rank_bounds(self):
        E = Curve.short(-36, 0)
        self.assertEqual(len(E.representatives(6)), 6)
        self.assertEqual(E.rank_lower_bound(6), 1)
        self.assertEqual(len(E.representatives(20)), 8)
        self.assertEqual(E.rank_lower_bound(20), 1)
        # 389a1. Three classes already force rank at least two.
        E = Curve(0, 1, 1, -2, 0)
        self.assertEqual(E.two_torsion(), (None,))
        self.assertEqual(len(E.representatives(25)), 3)
        self.assertEqual(E.rank_lower_bound(25), 2)
        self.assertEqual(len(E.representatives(50)), 4)
        self.assertEqual(E.rank_lower_bound(50), 2)

    def test_count_bound_uses_no_rounding(self):
        for t in (1, 2, 4):
            for c in list(range(1, 200)) + [t * 2**1024 + j for j in (-1, 0, 1)]:
                b = lower_bound(c, t)
                self.assertGreaterEqual(t * 2**b, c)
                if b:
                    self.assertLess(t * 2**(b - 1), c)

    def test_small_models(self):
        for a in range(-3, 4):
            for b in range(-3, 4):
                if not 4 * a**3 + 27 * b**2:
                    continue
                E = Curve.short(a, b)
                points = direct_points(a, b, 12)
                with self.subTest(a=a, b=b):
                    self.assertEqual(set(E.points(12)), points)
                    self.assertEqual(len(list(E.points(12))), len(points))
                    torsion = E.two_torsion()
                    for P in points:
                        self.assertIsNone(E.add(P, E.neg(P)))
                        D = E.add(P, P)
                        # A nonempty fiber is a coset of E(Q)[2].
                        expected = {E.add(P, T) for T in torsion}
                        self.assertEqual(set(E.halves(D)), expected)
                        self.assertEqual(len(E.halves(D)), len(expected))
                    reps = E.representatives(12)
                    for P, Q in combinations(reps, 2):
                        self.assertEqual(E.halves(E.add(P, E.neg(Q))), ())
                    for P in points:
                        self.assertEqual(sum(bool(E.halves(E.add(P, E.neg(Q))))
                                             for Q in reps), 1)

    def test_validation(self):
        with self.assertRaises(ValueError):
            Curve.short(0, 0)
        with self.assertRaises(ValueError):
            Curve.short(-3, 2)
        with self.assertRaises(TypeError):
            Curve.short(0.5, 1)
        E = Curve.short(-1, 0)
        with self.assertRaises(ValueError):
            E.halves((1, 1))
        with self.assertRaises(TypeError):
            E.halves((0.0, 0))
        with self.assertRaises(ValueError):
            E.representatives(-1)
        self.assertEqual(E.representatives(0), (None,))
        self.assertEqual(E.rank_lower_bound(0), 0)


if __name__ == "__main__":
    unittest.main()
