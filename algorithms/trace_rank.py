"""Compute a rank from just the primes in a Sturm table.

Promises for the search: one elliptic curve over Q produces all supplied
traces and has good reduction outside the declared set. Verification of a
finished certificate is finite and exhibits such a curve. See traces.md.
"""
from __future__ import annotations

import argparse
from itertools import count, product
from math import isqrt, prod
from pathlib import Path

from . import moments
from .euler import _check_prime, _trace, discriminant
from .fibers import Curve
from .numerals import decode, encode, integer
from .rank import NAMES, _int, _require

VERSION = "effective-bsd-traces-1"


def _support(omitted):
    ps = tuple(omitted)
    for p in ps:
        _check_prime(p)
    _require(len(set(ps)) == len(ps), "repeated omitted prime")
    return tuple(sorted(ps))


def sturm(omitted):
    """Floor of [SL2(Z):Gamma0(Q)]/6 for the common level."""
    ps = _support(omitted)
    wild = (64 if 2 in ps else 1) * (27 if 3 in ps else 1)
    return wild * prod(p*(p+1) for p in ps) // 6


def primes(omitted):
    """Required primes in increasing order, skipping all omissions."""
    ps = _support(omitted)
    bound = sturm(ps)
    composite = bytearray(bound+1)
    for p in range(2, isqrt(bound)+1):
        if not composite[p]:
            for j in range(p*p, bound+1, p):
                composite[j] = 1
    return [p for p in range(2, bound+1) if not composite[p] and p not in ps]


def _supported(delta, ps):
    if delta == 0:
        return False
    delta = abs(delta)
    for p in ps:
        while delta % p == 0:
            delta //= p
    return delta == 1


def table(omitted, traces):
    """Specify a table by a set of primes and a list of traces in prime order."""
    ps = _support(omitted)
    required = primes(ps)
    values = list(traces)
    _require(len(required) == len(values), "wrong number of prime traces")
    for p, a in zip(required, values):
        _require(_int(a)**2 <= 4*p, "trace violates the Hasse bound")
    return {"omitted": list(ps), "sturm": sturm(ps),
            "traces": [[p, a] for p, a in zip(required, values)]}


def _parse(record):
    _require(type(record) is dict, "expected a trace table")
    ps, entries = record.get("omitted"), record.get("traces")
    _require(type(ps) is list and type(entries) is list, "expected two lists")
    _int(record.get("sturm"))
    for pair in entries:
        _require(type(pair) is list and len(pair) == 2, "expected [prime, trace]")
        _int(pair[0])
    _require(record == table(ps, [v for _, v in entries]), "noncanonical trace data")
    return ps, entries


def _matches(model, ps, entries):
    d = abs(discriminant(model))
    return _supported(d, ps) and all(_trace(model, d, p) == a for p, a in entries)


def _boxes():
    """Normalized long models, by the max norm of (a4, a6)."""
    for h in count():
        for i in range(-h, h+1):
            for j in (range(-h, h+1) if abs(i) == h else (-h, h)):
                for a1, a2, a3 in product((0, 1), (-1, 0, 1), (0, 1)):
                    yield a1, a2, a3, i, j


def representative(record):
    """Halts under the promise. No stopping rule for unrealizable tables."""
    ps, entries = _parse(record)
    for model in _boxes():
        if _matches(model, ps, entries):
            return Curve(*model)
    raise AssertionError("unreachable")


def certificate(record):
    curve = representative(record)
    return {"format": VERSION, "data": record, "witness": moments.certificate(curve)}


def verify(record, proof):
    """Check the requested trace data, witness model, and two rank bounds."""
    ps, entries = _parse(record)
    _require(type(proof) is dict and proof.get("format") == VERSION, "unknown trace certificate")
    _parse(proof.get("data"))
    _require(record == proof["data"], "trace table mismatch")
    witness = proof.get("witness")
    curve = moments.certificate_curve(witness)
    raw = [getattr(curve, k) for k in NAMES]
    _require(all(x.denominator == 1 for x in raw), "expected an integral model")
    _require(_matches([int(x) for x in raw], ps, entries), "model does not realize the table")
    return moments.verify(curve, witness)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--omit", action="append", type=integer, default=[],
                        help="primes containing every bad prime (repeatable)")
    parser.add_argument("--primes", action="store_true", help="print the required primes")
    parser.add_argument("--verify", type=Path, help="verify a certificate")
    parser.add_argument("traces", nargs="*", type=integer, help="traces in increasing prime order")
    args = parser.parse_args()
    try:
        if args.primes:
            _require(not args.verify and not args.traces, "use --primes with --omit only")
            print(encode(primes(args.omit)), end="")
            return
        if args.verify:
            proof = decode(args.verify.read_text(encoding="utf8"))
            _require(type(proof) is dict, "expected certificate object")
            data = table(args.omit, args.traces) if args.omit or args.traces else proof.get("data")
            rank = verify(data, proof)
            print("Verified rank", rank)
            return
        data = table(args.omit, args.traces)
        print(encode(certificate(data)), end="")
    except (ValueError, ArithmeticError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
