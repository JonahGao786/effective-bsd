import unittest
from fractions import Fraction as F
from math import gcd

from algorithms import angles, congruent, rank
from algorithms.euler import discriminant
from algorithms.numerals import decode, encode


class AngleTests(unittest.TestCase):
    def test_invalid(self):
        for args in [(1, 1, 1), (1, -1, 1), (1, 2, 4), (1, 0, 7),
                     (1, 1, -2), (0, 3, 5), (-1, 1, 2)]:
            with self.assertRaises(ValueError):
                angles.certificate(*args)
        for invalid in [True, 2.0, "2"]:
            with self.assertRaises(TypeError):
                angles.curve(invalid, 1, 2)
        with self.assertRaises(TypeError):
            angles.check_sides(1, 1, 2, (2.0, 2, 2))
        with self.assertRaises(ValueError):
            angles.triangle_point(1, 1, 2, (2, 2, 4))

    def test_equilateral_torsion(self):
        c = angles.curve(1, 1, 2)
        P = angles.triangle_point(1, 1, 2, (2, 2, 2))
        self.assertEqual(P, (3, 6))
        self.assertEqual(c.add(P, P), (1, 0))
        false_no = {"format": angles.VERSION, "n": 1, "s": 1, "r": 2,
                    "rank_zero": rank.certificate(c)}
        self.assertEqual(rank.verify(c, false_no["rank_zero"]), 0)
        with self.assertRaisesRegex(ValueError, "extra torsion"):
            angles.verify(1, 1, 2, false_no)
        for k in [1, 2, 3, 13, 100]:
            rec = angles.certificate(k*k, 1, 2)
            self.assertTrue(angles.verify(k*k, 1, 2, rec))
            self.assertTrue(angles.check_sides(k*k, 1, 2, rec["triangle"]))

    def test_classical(self):
        for n in range(1, 17):
            self.assertEqual(angles.decide(n, 0, 1), congruent.is_congruent(n))

    def test_curve_and_point_formulas(self):
        witness_count = 0
        for r in range(1, 8):
            for s in range(-r+1, r):
                if gcd(s, r) != 1:
                    continue
                for n in (1, 2, 5):
                    args = (n, s, r)
                    E = angles.curve(*args)
                    model = (0, 2*s*n, 0, -(r*r-s*s)*n*n, 0)
                    self.assertEqual(discriminant(model), 64*r*r*(r*r-s*s)**2*n**6)
                    self.assertEqual(set(E.two_torsion()),
                                     {None, (0, 0), (n*(r-s), 0), (-n*(r+s), 0)})
                    for P in E.two_torsion():
                        with self.assertRaises(ValueError):
                            angles.point_triangle(*args, P)
                    for P in E.points(35):
                        if P is None or not P[1]:
                            continue
                        witness_count += 1
                        sides = angles.point_triangle(*args, P)
                        self.assertTrue(angles.check_sides(*args, sides))
                        Q = angles.triangle_point(*args, sides)
                        self.assertEqual(angles.point_triangle(*args, Q), sides)
                        self.assertGreater(Q[0], 0)
        self.assertGreater(witness_count, 20)

    def test_four_angles(self):
        for s, expected in [(-4, [False, False, False]), (-3, [True, False, False]),
                            (3, [False, False, True]), (4, [True, True, False])]:
            for n, yes in enumerate(expected, 1):
                rec = decode(encode(angles.certificate(n, s, 5)))
                self.assertIs(angles.verify(n, s, 5, rec), yes)
                if yes:
                    a, b, c = map(F, rec["triangle"])
                    self.assertEqual((a*a+b*b-c*c)/(2*a*b), F(s, 5))
                    self.assertEqual(a*b, 10*n)
                    rec["triangle"][0] = "0"
                else:
                    rec["rank_zero"]["rank"] = 1
                with self.assertRaises(ValueError):
                    angles.verify(n, s, 5, rec)

    def test_known_sides(self):
        for n, s, sides in [(1, -3, (3, F(10, 3), F(17, 3))),
                            (3, 3, (6, 5, 5)), (2, 4, (4, 5, 3))]:
            self.assertTrue(angles.check_sides(n, s, 5, sides))
            self.assertFalse(angles.check_sides(n, -s, 5, sides))
        with self.assertRaises(ValueError):
            angles.verify(3, 3, 5, angles.certificate(3, -3, 5))


if __name__ == "__main__":
    unittest.main()
