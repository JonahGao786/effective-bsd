"""Replay finite certificates and independently compare central derivatives.

The second calculation uses decimal Gauss-Legendre quadrature. Agreement is
a diagnostic. The proof of containment uses the analytic bounds in the paper.
Use --all to include the largest conductors, --regenerate to search again,
and --orders for higher derivatives on the small examples.
"""
from __future__ import annotations

import argparse
from decimal import Decimal as D, localcontext
from functools import lru_cache
from math import cos, pi
from pathlib import Path

from algorithms.analytic import derivative
from algorithms.euler import EulerData
from algorithms.numerals import decode, encode
from algorithms.rank import certificate, certificate_curve, verify

PI = D("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803")
EXAMPLES = Path(__file__).resolve().parents[1] / "verification" / "examples"


@lru_cache(maxsize=4)
def nodes(order):
    """Nodes and weights, starting Newton iteration with a float estimate."""
    result = []
    for j in range(1, order//2+1):
        x = D(cos(pi*(j-0.25)/(order+0.5)))
        for _ in range(8):
            a, b = D(1), x
            for k in range(2, order+1):
                a, b = b, ((2*k-1)*x*b - (k-1)*a)/k
            db = order*(x*b-a)/(x*x-1)
            x -= b/db
        w = 2/((1-x*x)*db*db)
        result.extend([(x, w), (-x, w)])
    return result


def gauss(data, level, orders, rule, cutoff):
    lam = 2*PI/D(level).sqrt()
    table = data.coefficients(int(D(cutoff)/lam)+1)
    result = [D(0)] * len(orders)
    T = 1
    while lam*T < cutoff:
        for x, w in nodes(rule):
            t = (3+x)*T/2
            log, q = t.ln(), (-lam*t).exp()
            last = int(D(cutoff)/(lam*t))
            value = D(0)
            for n in range(last, 0, -1):
                value = (value+table[n])*q
            for j, k in enumerate(orders):
                result[j] += value*T*w*log**k
        T *= 2
    return result


def run(r, regenerate, orders):
    path = EXAMPLES / f"rank{r}.json"
    text = path.read_text(encoding="utf8")
    record = decode(text)
    curve = certificate_curve(record)
    if verify(curve, record) != r or encode(record) != text:
        raise AssertionError(f"invalid rank {r} example")
    if regenerate and certificate(curve) != record:
        raise AssertionError(f"generation mismatch, rank {r}")
    data = EulerData(curve)
    N, w = record["conductor"], record["sign"]
    indices = [r]
    if orders and r <= 3:
        indices = [0, 2, 4, 8, 16, 32] if w == 1 else [1, 3, 5, 9, 17, 33]
    rules = (38, 54, 260) if r <= 3 else (28, 40, 130)
    v1, v2 = (gauss(data, N, indices, rule, rules[2]) for rule in rules[:2])
    for k, x, y in zip(indices, v1, v2):
        if abs(x-y) >= D(2)**(-88):
            raise AssertionError((r, k, "quadrature discrepancy", x, y))
        if k == r:
            interval = record["completed_derivative"]
            scale = 1 << interval["bits"]
            if not interval["low"] <= y*scale <= interval["high"]:
                raise AssertionError((r, k, "outside stored bounds", y))
        if orders and r <= 3:
            for h in [0, 16, 48] + ([96] if k <= 16 else []):
                a, b, bits = derivative(data, N, w, k, h)
                if not (a <= y*(1 << bits) <= b and ((b-a) << h) <= (1 << bits)):
                    raise AssertionError((r, k, h, "enclosure", a, b, y))
                if derivative(data, N, w, k+1, h).endpoints() != (0, 0):
                    raise AssertionError((r, k, h, "parity"))
        print(f"N={N} w={w} rank={r} k={k} completed={y:.24g} discrepancy={abs(x-y):.2e}",
              flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--regenerate", action="store_true")
    parser.add_argument("--orders", action="store_true")
    args = parser.parse_args()
    with localcontext() as context:
        context.prec = 72
        for r in range(6 if args.all else 4):
            run(r, args.regenerate, args.orders)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
