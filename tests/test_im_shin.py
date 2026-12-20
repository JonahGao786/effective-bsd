"""Local unit tests independent of the arXiv data file."""

from itertools import product
from pathlib import Path
import random
from tempfile import TemporaryDirectory
import unittest

from algorithms.im_shin import ImShin, _vectors, _weight


class WeightedForms(unittest.TestCase):
    def test_ellipsoid(self):
        # Strict diagonal dominance gives Q >= x²+y²+z² in this family.
        rng = random.Random(260919085)
        for _ in range(30):
            a, b, c = (rng.randint(5, 10) for _ in range(3))
            r, s, t = (rng.randint(-4, 4) for _ in range(3))
            form = a, b, c, r, s, t
            box = {}
            for x, y, z in product(range(-6, 7), repeat=3):
                q = a*x*x+b*y*y+c*z*z+r*x*y+s*x*z+t*y*z
                if q <= 36:
                    box[x, y, z] = q
            hits = list(_vectors(form, 36, False))
            self.assertEqual(len(hits), len(box))
            self.assertEqual({v: q for q, v in hits}, box)
            for n in range(1, 37):
                self.assertCountEqual(list(_vectors(form, n, True)),
                                      [(q, v) for v, q in box.items() if q == n])

    def test_degenerate(self):
        for form in [(1, 0, 0, 0, 0, 0), (1, 2, 3, 20, 1, -2)]:
            with self.assertRaises(ValueError):
                list(_vectors(form, 50, True))

    def test_local_weights(self):
        absent = (None, None, None)
        data = (1, 0, 0, 0, 1, 3)
        self.assertEqual(_weight(7, data, absent, (0, 0, 0)), (0, 0))
        self.assertEqual(_weight(7, data, absent, (2, 1, 1)), (1, 0))
        self.assertEqual(_weight(7, data, absent, (0, 3, 2)), (-1, 0))
        with self.assertRaisesRegex(ValueError, "exceptional line"):
            _weight(7, data, absent, (0, 3, 3))
        coords = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        self.assertEqual(_weight(1, None, coords, (3, 2, 2)), (0, 1))
        self.assertEqual(_weight(1, None, coords, (1, 2, 2)), (0, -1))
        self.assertEqual(_weight(1, None, coords, (1, 0, 2)), (0, 0))

    def test_missing_data(self):
        with TemporaryDirectory() as tmp:
            p = Path(tmp)/"wrong-version.html"
            p.write_text("<html>no tables</html>", encoding="utf8")
            with self.assertRaises(ValueError):
                ImShin(p)


if __name__ == "__main__":
    unittest.main()
