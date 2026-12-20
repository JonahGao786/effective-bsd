import unittest

from algorithms import triangle_search as ts
from algorithms.congruent import is_congruent
from algorithms.numerals import decode, encode


class TriangleRace(unittest.TestCase):
    def test_witness_and_exclusion(self):
        for n in (1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 20, 24, 28, 45, 54, 121):
            record = decode(encode(ts.certificate(n)))
            self.assertEqual(ts.verify(n, record), is_congruent(n))
            if "triangle" in record:
                record["triangle"][0] = "-1"
            else:
                record["central"]["high"] += 1
            with self.assertRaises(ValueError):
                ts.verify(n, record)

    def test_bad_records(self):
        positive = ts.certificate(5)
        with self.assertRaises(ValueError):
            ts.verify(6, positive)
        positive["accuracy"] = 12
        with self.assertRaises(ValueError):
            ts.verify(5, positive)
        for n in (0, -4, False):
            with self.assertRaises((TypeError, ValueError)):
                ts.certificate(n)

    def test_search_parameters(self):
        self.assertIsNone(ts.witness(5, 1, 2, 5))
        sides = ts.witness(5, 1, 5, 6)
        self.assertEqual(sides[0]*sides[1], 10)
        self.assertEqual(sides[0]**2+sides[1]**2, sides[2]**2)


if __name__ == "__main__":
    unittest.main()
