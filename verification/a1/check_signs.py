#!/usr/bin/env python3
"""Finite tests of the Gaussian character calculation.

Use exact arithmetic in Z[X]/Phi_M(X) with i = X^(M/4). The transform
is a direct sum over both coordinates. No Gauss sum, CRT decomposition
or numerical approximation enters its evaluation. These tests are finite.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import product
from math import isqrt, prod

from check_note import GAUSSIAN_UNITS, mul, primary, require, weight


def primes(bound):
    for p in range(2, bound + 1):
        if all(p % t for t in range(2, isqrt(p) + 1)):
            yield p


def character(a, p):
    value = pow(a, (p - 1) // 2, p)
    return -1 if value == p - 1 else value


def check_traces():
    count = 0
    for p in primes(1000):
        if p == 2:
            continue
        trace = -sum(character(x**3 - x, p) for x in range(p))
        if p % 4 == 3:
            require(trace == 0, ("inert", p))
        else:
            r = isqrt(p)
            choices = [(a, b) for a, b in product(range(-r, r + 1), repeat=2)
                       if a*a + b*b == p and primary((a, b))]
            require(len(choices) == 2 and all(2*a == trace for a, _ in choices),
                    ("split", p, trace, choices))
        for d in (5, 6, 7, 13, 14, 15, 22, 23, 30, 39, 46):
            if d % p == 0:
                continue
            actual = -sum(character(x**3 - d*d*x, p) for x in range(p))
            require(actual == trace * character(d, p), ("twist", d, p))
            count += 1
    require(count == 1823, "trace count")
    print(f"Matched {count} good-prime traces.", flush=True)


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def divide(poly, divisor):
    """Euclidean division by a monic polynomial, constant coefficient first."""
    require(divisor[-1] == 1, "nonmonic divisor")
    remainder = trim(poly[:])
    quotient = [0] * max(0, len(remainder) - len(divisor) + 1)
    while len(remainder) >= len(divisor):
        k = len(remainder) - len(divisor)
        quotient[k] = remainder[-1]
        for j, c in enumerate(divisor):
            remainder[k+j] -= quotient[k] * c
        trim(remainder)
    return trim(quotient), remainder


@lru_cache(None)
def cyclotomic(m):
    result = [-1] + [0] * (m - 1) + [1]
    for k in range(1, m):
        if m % k == 0:
            result, remainder = divide(result, cyclotomic(k))
            require(not remainder, ("cyclotomic", m, k))
    return result


def test_twist(d):
    even = d % 2 == 0
    e = d // 2 if even else d
    m = 4 * e
    factors = [p for p in primes(e) if e % p == 0]
    require(prod(factors) == e and e % 2, ("not squarefree", d))
    sign = 1 if d % 8 in (1, 2, 3) else -1

    def coeff(a, b):
        chi = prod(character(a*a + b*b, p) for p in factors)
        return mul((chi, 0), weight((a, b), even))

    # A nonzero coefficient is a fourth root of unity.
    nonzero = []
    for a, b in product(range(m), repeat=2):
        u = coeff(a, b)
        if u != (0, 0):
            nonzero.append((a, b, e * GAUSSIAN_UNITS.index(u)))

    phi = cyclotomic(m)
    count = 0
    for r, s in product(range(m), repeat=2):
        h = [0] * m
        for a, b, j in nonzero:
            h[(r*a + s*b + j) % m] += 1
        if even:
            value = mul((0, sign*m), coeff(r, s))
        elif (r + s) % 2:
            value = (0, 0)
        else:
            # Divide r + i s by 1 + i in Z[i].
            value = mul((sign*m, sign*m), coeff((r+s)//2, (s-r)//2))
        h[0] -= value[0]
        h[e] -= value[1]
        require(not divide(h, phi)[1], ("Fourier result", d, r, s))
        count += 1
    require(count == m*m, ("frequency count", d))
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="number of worker processes")
    args = parser.parse_args()
    require(args.jobs >= 1, "expected a positive worker count")
    check_traces()
    twists = [d for d in range(1, 51) if all(d % (p*p) for p in primes(isqrt(d)))]
    twists.sort(key=lambda d: d if d % 2 else d // 2, reverse=True)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        count = sum(pool.map(test_twist, twists))
    require(len(twists) == 31 and count == 274928, "total count")
    print(f"Matched {count} frequencies for all {len(twists)} squarefree d from 1 through 50.")


if __name__ == "__main__":
    main()
