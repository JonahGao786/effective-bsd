"""Independent finite-field counts, scaling checks and q-expansion digests."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from random import Random
import unittest

from algorithms.euler import (EulerData, conductor_candidates, discriminant,
                              euler_coefficients, minimal_model, point_count,
                              signed_candidates)
from algorithms.fibers import Curve


# label, integral coefficients, minimal discriminant and SHA-256 of
# a_0,...,a_1000 as comma-separated ASCII integers without a trailing newline.
# Reference data source: https://www.lmfdb.org/EllipticCurve/Q/download_qexp/{label}/1000
REFERENCES = (
    ("11.a3", (0, -1, 1, 0, 0), -11,
     "3e72e5fae1a692cbec925c6dc99b5c886894159a54a53e9a1e55885f8d08872e"),
    ("32.a3", (0, 0, 0, -1, 0), 64,
     "77cc1d484e05549c93e3c47c3adceb7269de845ee12be452fcef8d5050d781a9"),
    ("36.a1", (0, 0, 0, -135, -594), 5038848,
     "c923c69def6297221ab2403a989a51ebce065d6b81d62696178c1eaf57001b2b"),
    ("37.a1", (0, 0, 1, -1, 0), 37,
     "abf06d28fb411d1ec7d28467dac6b82a69a2a28368ea93dc0551b955aa9d37d1"),
    ("256.a1", (0, 1, 0, -13, -21), 32768,
     "82647d20051cae8077b744252999f1eacc0af359e99551c1e590de3fa2e12070"),
    ("389.a1", (0, 1, 1, -2, 0), 389,
     "ef0963ad8d1abbbda07c5d4e16d36d700a935dc7a28cc435148716760c21901f"),
)


def brute_count(model, p):
    a1, a2, a3, a4, a6 = model
    return 1 + sum((y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % p == 0
                   for x, y in product(range(p), repeat=2))


class EulerTests(unittest.TestCase):
    def test_reference_q_expansions(self):
        for label, model, delta, digest in REFERENCES:
            E = EulerData(Curve(*model))
            with self.subTest(label=label):
                self.assertEqual(E.discriminant, delta)
                self.assertIn(int(label.split(".")[0]), E.conductors)
                self.assertLessEqual(len(E.candidates), 56)
                self.assertEqual(len(set(E.candidates)), 2*len(E.conductors))
                table = E.coefficients(1000)
                data = ",".join(map(str, table)).encode("ascii")
                self.assertEqual(sha256(data).hexdigest(), digest)

    def test_nonminimal_and_fractional_inputs(self):
        for label, model, delta, _ in REFERENCES:
            E = Curve(*model)
            reference = EulerData(E)
            for u in (F(2), F(3), F(7), F(210), F(1, 5), F(19, 35)):
                with self.subTest(label=label, u=u):
                    C = Curve.short(E.a*u**4, E.b*u**6)
                    self.assertEqual(discriminant(minimal_model(C)), delta)
                    self.assertEqual(signed_candidates(C), reference.candidates)
                    self.assertEqual(euler_coefficients(C, 100),
                                     reference.coefficients(100))

    def test_curves_with_additive_and_multiplicative_reduction(self):
        self.assertEqual(conductor_candidates(Curve.short(-1, 0)), (4, 8, 16, 32, 64))
        E = EulerData(Curve.short(-36, 0))
        self.assertEqual(len(E.candidates), 56)
        self.assertIn((576, -1), E.candidates)
        self.assertEqual(E.local_factor(2), (1,))
        self.assertEqual(E.local_factor(3), (1,))
        self.assertEqual(E.local_factor(5), (1, 2, 5))
        E = EulerData(Curve(0, -1, 1, -10, -20))
        self.assertEqual(E.local_factor(11), (1, -1))
        self.assertEqual(E.conductors, (11,))
        E = EulerData(Curve(0, 0, 1, -1, 0))
        self.assertEqual(E.local_factor(37), (1, 1))
        self.assertEqual(E.conductors, (37,))
        E = EulerData(Curve(1, -1, 0, -123, -667))
        self.assertEqual(E.discriminant, -90699264)
        self.assertEqual(E.conductors, (18, 54, 162, 486))

    def test_finite_field_counts(self):
        # Include singular cubics. No Euler-factor formula is used here.
        rng = Random(2263)
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            for _ in range(40):
                model = tuple(rng.randrange(p) for _ in range(5))
                self.assertEqual(point_count(model, p), brute_count(model, p))
            for r in range(p):
                model = (0, 0, 0, -3*r*r, 2*r**3)
                self.assertEqual(point_count(model, p), brute_count(model, p))

    def test_incremental_generation_and_validation(self):
        E = EulerData(Curve(0, 0, 1, -7, 6))
        self.assertEqual(E.conductors, (5077,))
        reference = euler_coefficients(Curve(0, 0, 1, -7, 6), 310)
        for i in (0, 1, 3, 2, 16, 83, 30, 50, 190, 310):
            self.assertEqual(E.coefficients(i), reference[:i+1])
        E.coefficients(50)[3] = 1234
        self.assertEqual(E.coefficients(4), reference[:5])
        for n in (-5, 0, 1, 4, 6, 49, True):
            with self.assertRaises(ValueError):
                E.ap(n)
        for n in (-1, F(1, 2), True):
            with self.assertRaises(ValueError):
                E.coefficients(n)


if __name__ == "__main__":
    unittest.main()
