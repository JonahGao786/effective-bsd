"""Exact arithmetic of Theorem 1.1 on supplied finite-descent data.

This module does not compute Selmer groups. Callers must supply true orders
and a count of distinct rational classes. Shape checks cannot certify the
arithmetic origin of the inputs. See the manuscript for a uniform algorithm.
"""

from dataclasses import dataclass
from itertools import count
from math import isqrt


@dataclass(frozen=True)
class Result:
    level: int
    rank: int
    primary_order: int
    # Entry i-1 counts copies of Z/(p**i)Z. Trailing zeroes are retained.
    multiplicities: tuple[int, ...]


def _exponent(n: int, p: int) -> int:
    """Exact logarithm at a validated prime, rejecting malformed inputs."""
    if type(n) is not int or n < 1:
        raise ValueError("orders must be positive integers")
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    if n != 1:
        raise ValueError("order is not a power of the specified prime")
    return k


def _prime(p: int) -> None:
    if type(p) is not int or p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError("p must be prime")


def stop(p: int, classes: int, torsion: int, previous: int, current: int) -> int | None:
    """Return rank at a successful level, or None when the test is inconclusive.

    torsion = #A(K)[p]. previous and current are consecutive Selmer
    orders, beginning with 1 and #Sel_p. classes counts points seen mod p.
    """
    _prime(p)
    if type(classes) is not int or classes < 1:
        raise ValueError("include at least the identity class")
    _exponent(torsion, p)
    u = _exponent(current, p) - _exponent(previous, p)
    if u < 0 or classes * previous > torsion * current:
        raise ValueError("class count or Selmer orders are inconsistent")
    return u if p * classes * previous > torsion * current else None


def descend(p, classes_at, selmer_order, torsion_order) -> Result:
    """Run the paper's search with three *external* exact subroutines.

    classes_at(j) counts the distinct classes modulo p seen at stage j.
    Each of the other functions takes a multiplier m and returns an order
    at m, not a dimension. The class list must eventually be exhaustive.
    Termination additionally uses finiteness of the p-primary part of Sha.
    """
    _prime(p)
    t = torsion_order(p)
    orders = [1]
    for j in count(1):
        current = selmer_order(p**j)
        rank = stop(p, classes_at(j), t, orders[-1], current)
        orders.append(current)
        if rank is None:
            continue
        sizes = [0]
        for i in range(1, j + 1):
            ti = t if i == 1 else torsion_order(p**i)
            sizes.append(_exponent(orders[i], p) - i * rank - _exponent(ti, p))
        layers = [b - a for a, b in zip(sizes, sizes[1:])]
        mult = tuple(a - b for a, b in zip(layers, layers[1:]))
        if layers[-1] != 0 or any(x < 0 for x in mult):
            raise ValueError("invalid primary group layers")
        return Result(j, rank, p**sizes[-1], mult)
    raise AssertionError("unreachable")
