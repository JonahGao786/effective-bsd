"""Independent checks of the omitted-factor rank algorithm."""
from copy import deepcopy
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import comb, gcd
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from algorithms import moments
from algorithms.analytic import derivative, functional_equation
from algorithms.enclosure import Grid, Interval
from algorithms.euler import EulerData, _trace
from algorithms.fibers import Curve
from algorithms.numerals import decode, encode

EXAMPLES = Path(__file__).resolve().parents[1] / "verification" / "examples"
E11 = Curve(0, -1, 1, 0, 0)
E32 = Curve(0, 0, 0, -1, 0)
E37 = Curve(0, 0, 1, -1, 0)


def record(d):
    return decode((EXAMPLES / f"moment{d}.json").read_text(encoding="utf8"))


class GoodSeries(TestCase):
    def test_weighted_scaling(self):
        self.assertEqual(moments.integral_model(Curve(0, 0, F(1, 8), F(-1, 16), 0)),
                         (0, 0, 1, -1, 0))
        scaled = moments.integral_model(Curve("1/2", "1/9", "1/27", "1/16", "1/64"))
        self.assertEqual(scaled, (3, 4, 8, 81, 729))

    def test_avoids_every_excluded_prime(self):
        # Rescaling by two also excludes the genuinely good prime 2.
        for curve in (E11, E32, E37, Curve(0, 0, 8, -16, 0), Curve(0, 1, 1, -2, 0)):
            data = moments.Retained(curve)
            full = EulerData(curve).coefficients(1200)
            expected = [a if gcd(n, data.delta) == 1 else 0 for n, a in enumerate(full)]
            with patch.object(moments, "_trace", wraps=_trace) as trace:
                for limit in (0, 1, 10, 5, 47, 200, 1200):
                    self.assertEqual(data.coefficients(limit), expected[:limit+1])
                self.assertTrue(trace.called)
                for call in trace.call_args_list:
                    self.assertNotIn(call.args[2], data.omitted)

    def test_joint_scale_bound(self):
        for curve in (E11, E32, E37, Curve(0, 0, 8, -16, 0), Curve(0, 0, 0, -36, 0)):
            data = moments.Retained(curve)
            euler = EulerData(curve)
            n, _ = functional_equation(euler)
            for p in data.omitted:
                n *= p**(len(euler.local_factor(p))-1)
            self.assertEqual(data.scale_bound % n, 0)

    def test_argument_validation(self):
        data = moments.Retained(E11)
        for bad in (True, -1, 1.5, "2"):
            with self.assertRaises(ValueError):
                data.coefficients(bad)
            with self.assertRaises(ValueError):
                moments.moment(data, bad)
            with self.assertRaises(ValueError):
                moments.moment(data, 1, bad)


class IncompleteMoments(TestCase):
    def test_cross_derivatives(self):
        # Secondary numerical comparison at higher orders. Expand the product
        # with the completion factor by Leibniz, including all cross terms.
        with localcontext() as ctx:
            ctx.prec = 70
            for curve in (E11, E32):
                data, full = moments.Retained(curve), EulerData(curve)
                level, sign = functional_equation(full)
                terms = [(1, 1)]
                for p in data.omitted:
                    terms = [(d*p**i, a*b) for d, a in terms
                             for i, b in enumerate(full.local_factor(p)) if b]
                derivs = []
                root = Decimal(level).sqrt()
                for k in range(7):
                    b = derivative(full, level, sign, k, 84)
                    derivs.append(Decimal(b.low + b.high) / (2 << b.bits))
                    expected = sum(comb(k, i) * v * c * (-(d * root).ln())**(k-i) / (d*root)
                                   for i, v in enumerate(derivs) for d, c in terms)
                    value = moments.moment(data, k, 20)
                    self.assertLessEqual(value.high - value.low, 1 << (value.bits-20))
                    self.assertLessEqual(value.low, expected * (1 << value.bits))
                    self.assertGreaterEqual(value.high, expected * (1 << value.bits))

    def test_leading_term(self):
        # A rational interval check at the known first nonzero order. Here
        # the order-zero or order-one leading coefficient uses no logarithm.
        for curve, d, k in [(E11, 11, 0), (E37, 37, 1)]:
            data = EulerData(curve)
            n, w = functional_equation(data)
            self.assertEqual(w, (-1)**k)
            v = derivative(data, n, w, k, 80)
            grid = Grid(v.bits)
            factor = sum(F(a, d**i) for i, a in enumerate(data.local_factor(d)))
            ref = grid.mul(grid.inv_sqrt(n), grid.scale(Interval(v.low, v.high), factor))
            actual = moments.Bound(**record(d)["moment"])
            gap = grid.bits - actual.bits
            self.assertLessEqual(actual.low << gap, ref.low)
            self.assertGreaterEqual(actual.high << gap, ref.high)

    def test_replay(self):
        for d, k in ((11, 0), (37, 1)):
            proof = record(d)
            self.assertEqual(decode(encode(proof)), proof)
            self.assertEqual(moments.verify(moments.certificate_curve(proof), proof), k)

    def test_fresh_and_corrupt(self):
        with patch("algorithms.euler._minimal_data", side_effect=AssertionError):
            self.assertEqual(moments.certificate(E11), record(11))
            self.assertEqual(moments.rank(E32), 0)
        for key, value in (("format", "unknown"), ("abs_discriminant", 7), ("rank", True),
                           ("independent_mod_two", [["0", "0"]]), ("omitted", []),
                           ("two_torsion_order", 2), ("moment", {}), ("accuracy", -1)):
            bad = deepcopy(record(11))
            bad[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                moments.verify(E11, bad)
        with self.assertRaises(ValueError):
            moments.verify(E37, record(11))
