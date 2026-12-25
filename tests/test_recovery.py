"""Finite cutoff, oracle access, signs, and different local reduction types."""
from fractions import Fraction
from unittest import TestCase
from unittest.mock import patch

from algorithms import recovery as rec
from algorithms.analytic import functional_equation
from algorithms.euler import EulerData, _trace
from algorithms.fibers import Curve
from algorithms.moments import GoodTraces, Retained
from algorithms.numerals import decode, encode


E11 = Curve(0, -1, 1, 0, 0)
E15 = Curve(1, 1, 1, 0, 0)
E27 = Curve(0, 0, 1, 0, -7)
E32 = Curve(0, 0, 0, -1, 0)
E37 = Curve(0, 0, 1, -1, 0)


def eta11(n):
    """Coefficients of eta(z)^2 eta(11z)^2 by Euler's pentagonal identity."""
    a = [0, 1]+[0]*(n-1)
    for step in (1, 1, 11, 11):
        b = a.copy()
        k = 1
        while step*k*(3*k-1)//2 < n:
            for delta in (-1, 1):
                shift = step*k*(3*k+delta)//2
                for j in range(shift+1, n+1):
                    b[j] += (-1)**k*a[j-shift]
            k += 1
        a = b
    return a


def known(curve, omitted):
    """Independent local minimization followed by full-series testing."""
    data = EulerData(curve)
    return rec.Profile(*functional_equation(data), {p: data.local_factor(p) for p in omitted})


class RecoveryTests(TestCase):
    def test_no_model_or_omitted_queries(self):
        read = []
        a = eta11(9942)

        def oracle(p):
            self.assertNotEqual(p, 11)
            self.assertLessEqual(p, 9942)
            read.append(p)
            return a[p]

        data = GoodTraces([11], oracle)
        self.assertEqual(rec.extraction(data)[:3], (17, 11, 9942))
        expected = rec.Profile(11, 1, {11: (1, -1)})
        self.assertEqual(rec.recover(data), expected)
        self.assertLess(max(read), 300)
        self.assertEqual(rec.packed(data), expected)
        self.assertEqual(read, sorted(set(read)))
        self.assertGreater(max(read), 9900)

    def test_packed_with_dilation_and_sign(self):
        log = []
        self.assertEqual(rec.packed(Retained(E32), log=log), rec.Profile(32, 1, {2: (1,)}))
        self.assertEqual(log[0][-3:], (2, 1, 1))
        self.assertEqual(rec.packed(Retained(E15)), known(E15, (3, 5)))

    def test_both_signs_and_all_types(self):
        for curve in (E11, E15, E27, E32, E37, Curve(0, 1, 1, -2, 0)):
            data = Retained(curve)
            profile = rec.recover(data)
            self.assertEqual(profile, known(curve, data.omitted))
            full = rec.Series(data, profile.local).coefficients(256)
            self.assertEqual(full, EulerData(curve).coefficients(256))
        self.assertEqual(rec.recover(Retained(E37)).sign, -1)

    def test_zero_trace_and_additive_together(self):
        read = []

        def trace(model, delta, p):
            self.assertNotIn(p, (2, 3))
            read.append(p)
            return _trace(model, delta, p)

        with patch("algorithms.moments._trace", side_effect=trace):
            data = Retained(E27, omit=[2])
            log = []
            self.assertEqual(rec.recover(data, log=log),
                             rec.Profile(27, 1, {2: (1, 0, 2), 3: (1,)}))
            self.assertIn(("leading", 9, 2, 1), log)
        self.assertTrue(read)

    def test_omitted_good_prime(self):
        data = Retained(E11, omit=[2])
        self.assertEqual(rec.recover(data), rec.Profile(11, 1, {2: (1, 2, 2), 11: (1, -1)}))
        self.assertEqual(rec.level(data), 484)
        self.assertEqual(rec.recover(data), known(E11, data.omitted))

    def test_model_scaling_and_report(self):
        scaled = Curve(0, Fraction(-1, 4), Fraction(1, 8), 0, 0)
        data = Retained(scaled)
        report = rec.report(data)
        self.assertEqual(decode(encode(report)), report)
        self.assertEqual(report["inverse_euler"], {"11": [1, -1]})
        self.assertEqual(report["sign"], 1)
        self.assertEqual(report["conductor"], 11)

    def test_inputs_and_local_decoding(self):
        for bad in ([1], [2, 2], [9], [True], [2.0]):
            with self.assertRaises(ValueError):
                GoodTraces(bad, lambda _: 0)
        for invalid in (True, 3, Fraction(1)):
            with self.assertRaises(ValueError):
                GoodTraces([11], lambda _: invalid).coefficients(2)
        with self.assertRaises(ValueError):
            Retained(E11, omit=[4])
        for p in (2, 3, 5, 7, 11, 101):
            for trace in range(-p, p+1):
                self.assertEqual(rec._decode(p, (1-p)*trace), (1, -trace, p))
            for sign in (1, -1):
                self.assertEqual(rec._decode(p, (1-p*p)*sign), (1, -sign))
            with self.assertRaises(ArithmeticError):
                rec._decode(p, p*p)
