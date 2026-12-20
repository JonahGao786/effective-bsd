"""Exact batch version of Tunnell's test, with no third-party dependencies.

The coefficient at n is evaluated on the squarefree part of n. The rank
input and the interpretation as a triangle test are stated in the paper.
Run "python algorithms/congruent_batch.py 1000000" for a reproducible count.
"""

import argparse
from hashlib import sha256
from math import isqrt


def _g(length: int) -> list[int]:
    """Return [q^(8i+1)]g for 0 <= i < length by Tunnell's binary expansion."""
    g = [0] * length
    # Each positive odd y accounts for exactly one of +/-y congruent to 1 mod 4.
    for y in range(1, isqrt(8 * (length - 1) + 1) + 1, 2):
        start = (y * y - 1) // 8
        g[start] += 1
        for z in range(1, isqrt(length - 1 - start) + 1):
            g[start + z * z] += -2 if z % 2 else 2
    return g


def _theta(length: int, t: int, parity: int) -> list[int]:
    """Compress the part of sum_x q^(t*x*x) with x of the specified parity."""
    weights = [0] * length
    bound = isqrt(8 * (length - 1) // t + parity)
    for x in range(parity, bound + 1, 2):
        weights[t * (x * x - parity) // 8] = 1 if x == 0 else 2
    return weights


def _pack(values: list[int], width: int) -> int:
    digits = b"".join(v.to_bytes(width, "little") for v in values)
    return int.from_bytes(digits, "little")


def _convolve(g: list[int], weights: list[int]) -> list[int]:
    """Low product to len(weights); weights are nonnegative, g may be signed."""
    length = len(weights)
    g = g[:length]
    shift = max(0, -min(g))
    shifted = [v + shift for v in g]
    # Every digit of the entire product is at most bound. There are no carries.
    bound = max(shifted) * sum(weights)
    width = max(1, (bound.bit_length() + 7) // 8)
    product = _pack(shifted, width) * _pack(weights, width)
    digits = product.to_bytes((2 * length - 1) * width, "little")
    result = []
    prefix = 0
    for i, weight in enumerate(weights):
        prefix += weight
        slot = digits[i * width : (i + 1) * width]
        result.append(int.from_bytes(slot, "little") - shift * prefix)
    return result


def coefficients(limit: int) -> list[int]:
    """Return signed coefficients on squarefree parts for 1..limit, with sentinel 0."""
    if type(limit) is not int:
        raise TypeError("limit must be a positive integer")
    if limit <= 0:
        raise ValueError("limit must be a positive integer")
    values = [0] * (limit + 1)
    g = _g((limit - 1) // 8 + 1)
    for factor, t in ((1, 2), (2, 4)):
        for parity in (0, 1):
            # r = factor * m, m = 8*i + 1 + t*parity.
            start = factor * (1 + t * parity)
            step = 8 * factor
            if start <= limit:
                length = (limit - start) // step + 1
                values[start::step] = _convolve(g, _theta(length, t, parity))
    # In increasing order, replace each multiple of k^2 by its smaller index.
    # The same pass has already handled further powers of k in that index.
    for k in range(2, isqrt(limit) + 1):
        square = k * k
        for n in range(square, limit + 1, square):
            values[n] = values[n // square]
    return values


def decisions(limit: int) -> bytes:
    """One byte per n=1,...,limit in order; byte 1 for yes and 0 for no."""
    values = coefficients(limit)
    return bytes(values[n] == 0 for n in range(1, limit + 1))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, help="inclusive positive upper bound")
    parser.add_argument("--list", action="store_true", help="print affirmative inputs only")
    args = parser.parse_args()
    if args.limit <= 0:
        parser.error("limit must be positive")
    mask = decisions(args.limit)
    if args.list:
        for n, yes in enumerate(mask, 1):
            if yes:
                print(n)
        return
    print(f"limit={args.limit}")
    print(f"congruent={sum(mask)}")
    print(f"noncongruent={len(mask) - sum(mask)}")
    print(f"mask_sha256={sha256(mask).hexdigest()}")


if __name__ == "__main__":
    main()
