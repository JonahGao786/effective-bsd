"""Cross-check Im and Shin's Appendix C and their signs and central-value ratios.

Give the unmodified v2 arXiv HTML file as the argument. All enclosures
use exact rationals, with the completed derivative normalization of the paper.
"""

import argparse
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from algorithms.analytic import derivative, functional_equation
from algorithms.angles import curve
from algorithms.congruent import squarefree_part
from algorithms.euler import EulerData
from algorithms.im_shin import ImShin


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def class_key(d, p):
    e = int(d % p == 0)
    # For a squarefree d the unit part modulo 8 or 3 specifies its local square class.
    return e, (d // p**e) % (8 if p == 2 else 3)


def valuation(n, p):
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def local_levels(j):
    caps = {}
    for d in (1, -1, 2, -2, 3, -3, 6, -6):
        level, _ = functional_equation(EulerData(curve(abs(d), j if d > 0 else -j, 5)))
        for p in (2, 3):
            key = p, class_key(d, p)
            exponent = valuation(level, p)
            require(caps.setdefault(key, exponent) == exponent, "inconsistent local data")
    return caps


class Twist(EulerData):
    """Reuse the base trace at good primes via a quadratic character."""

    def __init__(self, base, j, d, caps):
        self.base, self.twist = base, d
        super().__init__(curve(abs(d), j if d > 0 else -j, 5))
        levels = [N for N in self.conductors if all(
            valuation(N, p) == caps[p, class_key(d, p)] for p in (2, 3))]
        require(len(levels) == 1, "ambiguous conductor")
        self.candidates = ((levels[0], 1), (levels[0], -1))

    def _prime_trace(self, p):
        if p <= 5 or self.twist % p == 0:
            return super()._prime_trace(p)
        if p not in self._ap:
            symbol = 1 if pow(self.twist, (p-1)//2, p) == 1 else -1
            self._ap[p] = symbol * self.base._prime_trace(p)
        return self._ap[p]


def compare(paper, limit=150, bits=32):
    f = ImShin(paper)
    print("Matched expansion coefficients", f.check(), flush=True)
    counts = Counter()
    constants = {}
    for j in (3, 4):
        base, caps = EulerData(curve(1, j, 5)), local_levels(j)
        for m in range(1, limit+1, 2):
            if squarefree_part(m)[1] != 1:
                continue
            for tau in (1, -1, 2, -2):
                d = m*tau
                label = (j, d)
                answer = f.analyze(abs(d), j if tau > 0 else -j)
                if m <= 150 and answer.label:
                    require(answer.coefficient == f.reference[answer.label][m], label)
                data = Twist(base, j, d, caps)
                level, sign = functional_equation(data)
                require(sign == answer.sign, ("sign", label, level, sign, answer.sign))
                counts["signs"] += 1
                if sign < 0:
                    counts["negative_sign"] += 1
                    continue
                lo, hi = derivative(data, level, sign, 0, bits).endpoints()
                re, im = answer.coefficient
                norm = re*re+im*im
                if not norm:
                    require(lo <= 0 <= hi, ("central enclosure excludes zero", label))
                    counts["zero_contained"] += 1
                    continue
                require(0 < lo, ("need a tighter positive enclosure", label))
                counts["positive_central"] += 1
                # The quantity below must be kappa_r^2/(4*pi^2), constant per row.
                omega = int(m % 5 == 0) + int(j == 4 and m % 3 == 0)
                factor = Fraction(m, level*4**omega*norm**2)
                a, b = lo**2*factor, hi**2*factor
                low, high = constants.get(answer.label, (a, b))
                intersection = max(low, a), min(high, b)
                require(intersection[0] <= intersection[1], ("row constants disagree", label))
                constants[answer.label] = intersection
            if m % 10 == 1:
                print("checked cosine numerator ±" + str(j), "through odd part", m, flush=True)
    print("Common nonzero sample ratios in", len(constants), "rows")
    print("Checks passed", dict(counts))
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", type=Path)
    parser.add_argument("--limit", type=int, default=150)
    parser.add_argument("--bits", type=int, default=32)
    args = parser.parse_args()
    if args.limit <= 0 or args.bits < 0:
        parser.error("use positive --limit and nonnegative --bits")
    compare(args.paper, args.limit, args.bits)
