"""Finite group models for the stopping inequality, not arithmetic Selmer data."""

from itertools import product
import unittest

from algorithms.descent import descend, stop


class DescentTests(unittest.TestCase):
    def test_threshold(self):
        self.assertIsNone(stop(2, 4, 4, 8, 16))
        self.assertEqual(stop(2, 5, 4, 8, 16), 1)
        self.assertEqual(stop(2, 1, 1, 1, 1), 0)
        self.assertEqual(stop(3, 4, 1, 1, 9), 2)

    def test_models(self):
        for p, rank, torsion, sha in product(
            (2, 3, 5), range(4), ((), (1,), (4, 2)), ((), (1, 1), (2, 4, 4), (6,))
        ):
            def killed(m, group):
                i = 0
                while m > 1:
                    self.assertEqual(m % p, 0)
                    m //= p
                    i += 1
                return p**sum(min(i, a) for a in group)

            def t(m):
                return killed(m, torsion)

            def s(m):
                return m**rank * t(m) * killed(m, sha)

            size = t(p) * p**rank
            result = descend(p, lambda j: size if j >= 3 else 1, s, t)
            self.assertEqual(result.rank, rank)
            self.assertEqual(result.primary_order, p**sum(sha))
            self.assertEqual(result.multiplicities,
                             tuple(sha.count(i) for i in range(1, result.level)))
            self.assertGreater(result.level, max(sha + torsion, default=0))

    def test_malformed(self):
        for args in [(1, 1, 1, 1, 1), (4, 1, 1, 1, 4), (2, 1, 1, 1, 3),
                     (2, 0, 1, 1, 1), (2, 9, 4, 2, 4), (2, 1, 4, 4, 2)]:
            with self.assertRaises(ValueError):
                stop(*args)


if __name__ == "__main__":
    unittest.main()
