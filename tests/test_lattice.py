"""Independent checks of the translated theta-integral enclosures."""
import unittest
from fractions import Fraction
from math import isqrt

from algorithms.analytic import derivative, functional_equation
from algorithms.enclosure import Grid, Interval
from algorithms.euler import EulerData
from algorithms.fibers import Curve
from algorithms.lattice import _jacobi, _phase, central_value


class LatticeChecks(unittest.TestCase):
    def test_bad_inputs(self):
        for d, h in [(0, 4), (False, 3), (-3, 4), (12, 4), (1, -1), (3, 2.0)]:
            with self.assertRaises(ValueError):
                central_value(d, h)

    def test_jacobi(self):
        for b in range(1, 100, 2):
            if any(b % (k*k) == 0 for k in range(2, isqrt(b)+1)):
                continue
            primes = [p for p in range(2, b+1) if b % p == 0 and
                      all(p % k for k in range(2, isqrt(p)+1))]
            for a in range(0, 2*b):
                x = 1
                for p in primes:
                    x *= 0 if not a % p else (1 if any(
                        (t*t-a) % p == 0 for t in range(p)) else -1)
                self.assertEqual(_jacobi(a, b), x)

    def test_phases(self):
        g = Grid(60)
        for m in (4, 12, 16, 20, 100):
            for r in range(m):
                a, b = _phase(g, r, m)
                c, d = _phase(g, r+m//4, m)
                self.assertFalse(c.disjoint(-b))
                self.assertFalse(d.disjoint(a))
                self.assertFalse((g.mul(a, a)+g.mul(b, b)).disjoint(g.one))
                self.assertLess(max(a.high-a.low, b.high-b.low), 1 << 24)

    def test_all_residues(self):
        # Generic level/sign inference and Fourier coefficients from point counts.
        # The Gaussian lattice enclosure uses neither as input.
        h = 24
        for d in (1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 21, 22, 23, 26, 34, 41):
            with self.subTest(d=d):
                data = EulerData(Curve.short(-d*d, 0))
                level, sign = functional_equation(data)
                completed = derivative(data, level, sign, 0, h+16)
                g = Grid(completed.bits)
                factor = g.mul(g.pi.times(2), g.inv_sqrt(level))
                raw = g.mul(Interval(completed.low, completed.high), factor)
                lower, upper = central_value(d, h).endpoints()
                self.assertLessEqual(upper-lower, Fraction(1, 1 << h))
                self.assertLessEqual(lower, Fraction(raw.high, g.unit))
                self.assertLessEqual(Fraction(raw.low, g.unit), upper)
                self.assertEqual((lower <= 0 <= upper), sign == -1 or d in (34, 41))


if __name__ == "__main__":
    unittest.main()
