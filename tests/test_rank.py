"""Exact certificate regression tests. Decimal values are secondary checks."""
from __future__ import annotations

from copy import deepcopy
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from pathlib import Path
from random import Random
import sys
import unittest

from algorithms.analytic import derivative, fe_trial, functional_equation, scaled_form, _cutoff, _C
from algorithms.enclosure import Grid, Interval
from algorithms.euler import EulerData
from algorithms.fibers import Curve
from algorithms.numerals import decode, encode, decimal, integer, ratio, rational
from algorithms.rank import certificate, certificate_curve, rank, verify

EXAMPLES = Path(__file__).resolve().parents[1] / "verification" / "examples"


def example(r):
    return decode((EXAMPLES / f"rank{r}.json").read_text(encoding="utf8"))


class Numerals(unittest.TestCase):
    def test_digits(self):
        original = getattr(sys, "get_int_max_str_digits", lambda: None)()
        for length in (1, 499, 500, 501, 4300, 10001):
            for sign in (-1, 1):
                value = sign * (10**length - 1)
                text = ("-" if sign < 0 else "") + "9"*length
                self.assertEqual(decimal(value), text)
                self.assertEqual(integer(text), value)
                self.assertEqual(rational(ratio(F(value, 23))), F(value, 23))
                self.assertEqual(decode(encode({"a": [value, text]})), {"a": [value, text]})
        self.assertEqual(original, getattr(sys, "get_int_max_str_digits", lambda: None)())
        with self.assertRaises(ValueError):
            decode('{"a":0,"a":1}')
        for s in ("", "+", "--2", "00.1", "1 2", "7.0", "0x10"):
            with self.assertRaises(ValueError):
                integer(s)

    def test_large_translation(self):
        # This has a coefficient with 4800 decimal digits but the same
        # short model as y^2=x^3-x.
        R = 10**1600
        c = Curve(0, 3*R, 0, 3*R**2-1, R**3-R)
        self.assertEqual((c.a, c.b), (-1, 0))
        rec = decode(encode(certificate(c)))
        self.assertEqual(certificate_curve(rec), c)
        self.assertEqual(verify(c, rec), 0)


class Intervals(unittest.TestCase):
    def test_integer_enclosure(self):
        rng = Random(812)
        for bits in (2, 6, 17, 64, 107, 256):
            g = Grid(bits)
            for _ in range(80):
                a = F(rng.randrange(-10000, 10000), rng.randint(1, 1000))
                b = F(rng.randint(1, 10000), rng.randint(1, 1000))
                x = g.rational(a.numerator, a.denominator)
                y = g.rational(b.numerator, b.denominator)
                checks = [(x, a), (x+y, a+b), (x-y, a-b), (g.mul(x, y), a*b),
                          (g.scale(x, -b), -a*b)]
                if y.low > 0:
                    checks.append((g.reciprocal(y), 1/b))
                for interval, value in checks:
                    self.assertLessEqual(interval.low, value*g.unit)
                    self.assertGreaterEqual(interval.high, value*g.unit)
                n = rng.randint(1, 10**30)
                lo, hi = g.inv_sqrt(n)
                self.assertLessEqual(lo*lo*n, g.unit*g.unit)
                self.assertGreaterEqual(hi*hi*n, g.unit*g.unit)
                self.assertLessEqual(hi-lo, 1)
        with self.assertRaises(ValueError):
            Grid(1)
        with self.assertRaises(ValueError):
            Grid(10).reciprocal(Interval(0, 1))

    def test_special_functions(self):
        with localcontext() as context:
            context.prec = 105
            pi = D("3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117")
            for bits in (2, 9, 25, 64, 141, 256):
                g = Grid(bits)
                samples = [(g.pi, pi), (g.log_two, D(2).ln()), (g.log_three_halves, D("1.5").ln())]
                for n in (0, 1, 99, 500, 1001, bits*1000-1, bits*1000, bits*1001):
                    samples.append((g.exp_neg(g.rational(n, 1000)), (-D(n)/1000).exp()))
                for (lo, hi), reference in samples:
                    self.assertLessEqual(D(lo)/g.unit, reference)
                    self.assertGreaterEqual(D(hi)/g.unit, reference)

    def test_cutoff_inequality(self):
        rng = Random(1500)
        for _ in range(300):
            x = F(rng.randint(1, 1000), rng.randint(1, 1000))
            w = F(rng.randint(1, 1000), rng.randint(1, 1000))
            h = rng.randint(0, 140)
            m = _cutoff(x, w, h)
            self.assertGreaterEqual(m, 1)
            self.assertLessEqual(w * _C(x) * (m+1)**2 * (1 << h), 1 << int(x*(m+1)))

    def test_fallback(self):
        for c, N, sign in [(Curve.short(-1, 0), 32, 1),
                           (Curve.short(0, 1), 36, 1),
                           (Curve(0, 0, 1, -1, 0), 37, -1)]:
            data = EulerData(c)
            t = F(2, max(data.conductors))
            # Very small reciprocal values can require high precision.
            self.assertEqual(fe_trial(data, data.candidates, t, 480), ((N, sign),))
            self.assertEqual(functional_equation(data), (N, sign))
        with self.assertRaises(ValueError):
            scaled_form(data, 0, 20)
        with self.assertRaises(ValueError):
            derivative(data, N, sign, -1)
        with self.assertRaises(ValueError):
            derivative(data, N, True, 1)

    def test_completed_derivatives(self):
        # Independent Decimal Gauss-Legendre reference values.
        actual = ["0.133992261470093890798414", "0.296238908699800732300615",
                  "4.76702868626780955739540", "117.837959237939507409433"]
        for k, text in enumerate(actual):
            rec = example(k)
            data = EulerData(certificate_curve(rec))
            N, w = functional_equation(data)
            for h in (0, 16, 48):
                low, high = derivative(data, N, w, k, h).endpoints()
                self.assertLessEqual(low, F(text))
                self.assertGreaterEqual(high, F(text))
                self.assertLessEqual(high-low, F(1, 1 << h))
                self.assertEqual(derivative(data, N, w, k+1, h).endpoints(), (0, 0))
                for j in range(k):
                    self.assertFalse(derivative(data, N, w, j, h).excludes_zero())


class Certificates(unittest.TestCase):
    def test_sample_data(self):
        for k in range(4):
            rec = example(k)
            c = certificate_curve(rec)
            self.assertEqual(verify(c, rec), k)
            self.assertEqual(certificate(c), rec)
            self.assertEqual(decode(encode(rec)), rec)

    def test_scalings(self):
        for u in (F(1, 13), F(13, 17), F(2**10, 5**6)):
            c = Curve.short(-36*u**4, 0)
            rec = certificate(c)
            self.assertEqual(verify(c, rec), 1)
            self.assertGreaterEqual(len(rec["independent_mod_two"]), 3)
        self.assertEqual(rank(Curve.short(-1, 0)), 0)

    def test_invalid(self):
        rec = example(2)
        c = certificate_curve(rec)
        basis = rec["independent_mod_two"]
        for name, value in [
            ("format", "other"), ("model", ["0"]*5), ("model", ["0"]*4),
            ("conductor", 390), ("sign", -1), ("sign", True), ("rank", False),
            ("rank", 3), ("two_torsion_order", 4), ("accuracy", -1),
            ("fe_trials", []), ("fe_trials", [[0, 1, 32]]),
            ("fe_trials", [[1, 0, 32]]), ("fe_trials", [[1, 10, True]]),
            ("fe_trials", [[1, 10, 0]]),
            ("independent_mod_two", basis[:1]), ("independent_mod_two", basis*2),
            ("independent_mod_two", [["1", "1"]]), ("independent_mod_two", [[0, 1]]),
            ("completed_derivative", {})]:
            with self.subTest(field=name, value=value):
                with self.assertRaises(ValueError):
                    verify(c, {**rec, name: value})
        for key in ("low", "high", "bits"):
            bad = deepcopy(rec)
            bad["completed_derivative"][key] += 1
            with self.assertRaises(ValueError):
                verify(c, bad)
        with self.assertRaises(ValueError):
            verify(Curve.short(0, 1), rec)


if __name__ == "__main__":
    unittest.main()
