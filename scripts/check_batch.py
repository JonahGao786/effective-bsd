"""Check every signed coefficient by a divisor sieve and direct summation.

From the project root run "python -m scripts.check_batch 1000000".
This does not use the packed convolution, parity split, or square-removal
recurrence of algorithms.congruent_batch to calculate expected coefficients.
"""

import argparse
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path

from algorithms.congruent_batch import coefficients


def divisor_coefficients(limit: int) -> list[int]:
    """Use characters of discriminants -8 and -4 on odd divisors."""
    raw = [0] * (limit + 1)
    for factor, modulus, positive in ((1, 8, (1, 3)), (2, 4, (1,))):
        top = limit // factor
        # For odd u this is half the signed binary representation count.
        binary = [0] * (top + 1)
        for d in range(1, top + 1, 2):
            chi = 1 if d % modulus in positive else -1
            for u in range(d, top + 1, 2 * d):
                binary[u] += chi
        for u in range(1, top + 1, 2):
            b = binary[u]
            if not b:
                continue
            raw[factor * u] += b
            twice = 2 * b
            for z in range(1, isqrt((top - u) // 8) + 1):
                raw[factor * (u + 8 * z * z)] += -twice if z % 2 else twice
    # Last assignment uses the largest k whose square divides n.
    reduced = raw.copy()
    for k in range(2, isqrt(limit) + 1):
        k2 = k * k
        for i in range(1, limit // k2 + 1):
            reduced[i * k2] = raw[i]
    return reduced


def compare_lmfdb(path: Path, mask: bytes) -> None:
    """Optional agreement check against R. L. Rathbun's CN.rank in the LMFDB.

    The external data are not distributed with this program. The exact file is
    https://www.lmfdb.org/EllipticCurve/Q/CongruentNumbers?filename=CN.rank
    """
    digest = sha256(path.read_bytes()).hexdigest()
    if digest != "bc2df445347c0ee2fb714738359d27344da7ee04f20cb6b49509722c689e2d86":
        raise ValueError("expected the recorded CN.rank snapshot")
    ranks = Counter()
    with path.open("rb") as rows:
        for n, line in enumerate(rows, 1):
            index, rank = map(int, line.split())
            if index != n or rank < 0 or (rank > 0) != mask[n - 1]:
                raise AssertionError(f"CN.rank mismatch at input {n}")
            ranks[rank] += 1
    if sum(ranks.values()) != len(mask):
        raise AssertionError("CN.rank has the wrong length")
    print(f"lmfdb_matched={len(mask)}")
    print(f"rank_histogram={dict(sorted(ranks.items()))}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("--lmfdb", type=Path, help="local CN.rank file for 1000000 inputs")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("limit must be positive")
    if args.lmfdb is not None and args.limit != 1_000_000:
        parser.error("--lmfdb requires a limit of 1000000")
    expected = divisor_coefficients(args.limit)
    actual = coefficients(args.limit)
    if len(actual) != len(expected):
        raise AssertionError(f"length mismatch {len(actual)} versus {len(expected)}")
    for n in range(1, args.limit + 1):
        if actual[n] != expected[n]:
            raise AssertionError(f"n={n} packed={actual[n]} divisor={expected[n]}")
    mask = bytes(expected[n] == 0 for n in range(1, args.limit + 1))
    print(f"coefficients_matched={args.limit}")
    print(f"congruent={sum(mask)}")
    print(f"noncongruent={len(mask) - sum(mask)}")
    print(f"mask_sha256={sha256(mask).hexdigest()}")
    if args.lmfdb is not None:
        compare_lmfdb(args.lmfdb, mask)


if __name__ == "__main__":
    main()
