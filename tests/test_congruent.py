"""Independent checks of Tunnell's counts, theta coefficients and scaling."""

from fractions import Fraction
from math import isqrt
import unittest

from algorithms.congruent import analyze, is_congruent, squarefree_part


def signed_histogram(limit, a, b, c):
    """Brute force the original signed boxes, including each zero once."""
    counts = [0] * (limit + 1)
    bx, by, bz = (isqrt(limit // k) for k in (a, b, c))
    for x in range(-bx, bx + 1):
        for y in range(-by, by + 1):
            for z in range(-bz, bz + 1):
                n = a * x**2 + b * y**2 + c * z**2
                if n <= limit:
                    counts[n] += 1
    return counts


def eta_product(limit):
    """Truncate q * product_{k>=1} (1-q^(8k))(1-q^(16k))."""
    g = [0] * (limit + 1)
    g[1] = 1
    for step in (8, 16):
        for j in range(step, limit + 1, step):
            for i in range(limit, j - 1, -1):
                g[i] -= g[i - j]
    return g


def theta_coefficient(g, m, a):
    h = isqrt(m // a)
    return sum(g[m - a * x**2] for x in range(-h, h + 1))


class CongruentTests(unittest.TestCase):
    def test_invalid_inputs(self):
        for n in (0, -1, -82):
            with self.assertRaises(ValueError):
                is_congruent(n)
        for n in (None, "5", True, 6.0, Fraction(7)):
            with self.assertRaises(TypeError):
                is_congruent(n)

    def test_reduction(self):
        for n in range(1, 5001):
            r, s = squarefree_part(n)
            self.assertEqual(n, r * s**2)
            self.assertGreater(s, 0)
            self.assertFalse(any(r % (k * k) == 0 for k in range(2, isqrt(r) + 1)))
        # Includes repeated and overlapping square factors, far beyond 64 bits.
        s = 2**80 * 3**17 * 5**6
        self.assertEqual(squarefree_part(30 * s**2), (30, s))
        self.assertEqual(is_congruent(30 * s**2), is_congruent(30))

    def test_signed_boxes_and_eta_product(self):
        limit = 999
        A = signed_histogram(limit, 2, 1, 32)
        B = signed_histogram(limit, 2, 1, 8)
        C = signed_histogram(limit, 8, 2, 64)
        D = signed_histogram(limit, 8, 2, 16)
        g = eta_product(limit)
        nonzero = [0, 0]
        squarefree = 0
        for n in range(1, limit + 1):
            t = analyze(n)
            r = t.squarefree
            odd = r % 2
            counts = (A[r], B[r]) if odd else (C[r], D[r])
            m, a = (r, 2) if odd else (r // 2, 4)
            coeff = theta_coefficient(g, m, a)
            self.assertEqual((t.small_count, t.total_count), counts, n)
            self.assertEqual(2 * coeff, 2 * counts[0] - counts[1], n)
            self.assertEqual(t.coefficient, coeff, n)
            self.assertEqual(t.congruent, coeff == 0, n)
            if n == r:
                squarefree += 1
                nonzero[odd] += int(coeff != 0)
        # Tunnell, Invent. Math. 72 (1983), Table 1, p. 331.
        self.assertEqual(squarefree, 608)
        self.assertEqual(nonzero, [82, 165])

    def test_nonsquarefree_cases(self):
        # Applying the even forms directly to 12 or 24 reverses the answer.
        self.assertFalse(is_congruent(12))
        self.assertTrue(is_congruent(24))
        self.assertEqual(analyze(45).scale, 3)
        self.assertTrue(is_congruent(45))

    def test_nontrivial_cancellation(self):
        for n, small, total in [(34, 4, 8), (41, 16, 32), (210, 8, 16)]:
            t = analyze(n)
            self.assertEqual((t.small_count, t.total_count), (small, total))
            self.assertTrue(t.congruent)

    def test_residue_classes(self):
        for n in range(1, 10001):
            if n % 8 in (5, 6, 7):
                result = analyze(n)
                self.assertEqual(result.squarefree % 8, n % 8)
                self.assertEqual((result.small_count, result.total_count), (0, 0))
                self.assertTrue(result.congruent, n)

    def test_rational_triangles(self):
        for n, a, b, c, denominator in [
            (5, 9, 40, 41, 6),
            (6, 3, 4, 5, 1),
            (7, 175, 288, 337, 60),
            (210, 20, 21, 29, 1),
        ]:
            a, b, c = (Fraction(v, denominator) for v in (a, b, c))
            self.assertEqual(a**2 + b**2, c**2)
            self.assertEqual(a * b, 2 * n)
            self.assertTrue(is_congruent(n))


if __name__ == "__main__":
    unittest.main()
