"""Regression checks for packed exact convolution and square reduction."""

from hashlib import sha256
import unittest

from algorithms.congruent import analyze
from algorithms.congruent_batch import coefficients, decisions, _convolve
from scripts.check_batch import divisor_coefficients


class CongruentBatchTests(unittest.TestCase):
    def test_input_contract(self):
        for bad in (None, 1.0, False, "12"):
            with self.assertRaises(TypeError):
                coefficients(bad)
        for bad in (0, -2):
            with self.assertRaises(ValueError):
                decisions(bad)

    def test_no_carry_or_sign_leak(self):
        for scale in (1, 2**8 - 1, 2**8, 2**24 + 1):
            for g in ([0, 0, 0, 0], [-1, -1, -1, -1], [-7, 8, -2, 9], [1, 3, 8, 2]):
                g = [scale * a for a in g]
                weights = [2, 0, 1, 2]
                expected = [
                    sum(g[i - j] * weights[j] for j in range(i + 1))
                    for i in range(len(weights))
                ]
                self.assertEqual(_convolve(g, weights), expected)

    def test_endpoints_and_residues(self):
        expected = [0] + [analyze(n).coefficient for n in range(1, 5001)]
        for limit in [*range(1, 130), 255, 256, 257, 1023, 1024, 1025, 5000]:
            self.assertEqual(coefficients(limit), expected[: limit + 1], limit)
        self.assertEqual(divisor_coefficients(5000), expected)

    def test_first_million(self):
        mask = decisions(1_000_000)
        self.assertEqual(len(mask), 1_000_000)
        self.assertEqual(sum(mask), 553_177)
        self.assertEqual(
            sha256(mask).hexdigest(),
            "9ce6a257f860a04c33ff343ebf99b57ed6f7b206cf4ebd50d61a4cf93af92bc6",
        )


if __name__ == "__main__":
    unittest.main()
