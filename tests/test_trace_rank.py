"""Rank certificates with a set of primes and good traces as input."""
from copy import deepcopy
from itertools import islice
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from algorithms import trace_rank as tr
from algorithms.fibers import Curve
from algorithms.numerals import decode

ROOT = Path(__file__).resolve().parents[1] / "verification" / "examples"
EXAMPLE = tr.table([11], [-2, -1, 1, -2, 4, -2, 0])


def example(p):
    return decode((ROOT / f"trace{p}.json").read_text(encoding="utf8"))


class TraceRankTests(TestCase):
    def test_level_and_required_primes(self):
        self.assertEqual(tr.sturm([11]), 22)
        self.assertEqual(tr.sturm([37]), 234)
        self.assertEqual(tr.sturm([2]), 64)
        self.assertEqual(tr.sturm([3]), 54)
        self.assertEqual(tr.sturm([2, 3, 11]), 64*27*12*132)
        self.assertEqual(tr.primes([11]), [2, 3, 5, 7, 13, 17, 19])
        self.assertEqual(len(tr.primes([37])), 50)

    def test_enumerator(self):
        n = 12*25
        sample = set(islice(tr._boxes(), n))
        self.assertEqual(len(sample), n)
        self.assertTrue(all(max(abs(x[3]), abs(x[4])) <= 2 for x in sample))
        self.assertEqual(tr.representative(EXAMPLE), Curve(0, -1, 1, 0, 0))

    def test_example_ranks(self):
        self.assertEqual(tr.certificate(EXAMPLE), example(11))
        with patch.object(tr, "_boxes", side_effect=AssertionError("unexpected search")):
            for p, rank in ((11, 0), (37, 1)):
                proof = example(p)
                self.assertEqual(tr.verify(proof["data"], proof), rank)

    def test_untrusted_certificate(self):
        proof = example(11)
        for field, value in (
                (("data", "traces", 0, 1), -1),
                (("data", "traces", 0, 0), 3),
                (("data", "traces"), EXAMPLE["traces"][:-1]),
                (("data", "sturm"), 21),
                (("data", "omitted"), [11, 11]),
                (("witness", "rank"), 1),
                (("witness", "moment"), {"bits": 14, "low": 2, "high": 3}),
                (("witness", "model"), ["0", "0", "1", "-1", "0"])):
            bad = deepcopy(proof)
            obj = bad
            for key in field[:-1]:
                obj = obj[key]
            obj[field[-1]] = value
            with self.assertRaises(ValueError):
                tr.verify(bad["data"], bad)
        other = deepcopy(EXAMPLE)
        other["traces"][1][1] = 1
        with self.assertRaises(ValueError):
            tr.verify(other, proof)

    def test_input_checks(self):
        for ps, trace in (([11], [1]), ([11], [0]*6 + [False]), ([11], [3]+[0]*6),
                          ([4], []), ([2, 2], [])):
            with self.assertRaises(ValueError):
                tr.table(ps, trace)
        self.assertFalse(tr._supported(0, [3]))
        self.assertFalse(tr._supported(-27, [2]))
        self.assertTrue(tr._supported(-32, [2, 3]))
