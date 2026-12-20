"""Exact unbounded decimal input and output, keeping Python's digit guard intact."""
from __future__ import annotations

from fractions import Fraction
import json
import re

# All individual conversions use at most 500 decimal digits, below the
# smallest configurable limit in CPython. This is for trusted mathematical
# input. Use process limits on the size and cost of untrusted certificates.
_BLOCK = 500
_BASE = 10**_BLOCK


def integer(s: str) -> int:
    digits = s.strip()
    if not re.fullmatch(r"[+-]?[0-9]+", digits):
        raise ValueError("expected a decimal integer")
    sign = -1 if digits.startswith("-") else 1
    digits = digits.lstrip("+-")
    first = len(digits) % _BLOCK
    value = int(digits[:first]) if first else 0
    for i in range(first, len(digits), _BLOCK):
        value = value * _BASE + int(digits[i:i+_BLOCK])
    return sign * value


def rational(x) -> Fraction:
    """Accept integers, fractions, and strings such as '-23/17'."""
    if isinstance(x, bool) or not isinstance(x, (int, Fraction, str)):
        raise TypeError("use an exact rational number or string")
    if isinstance(x, str) and re.fullmatch(r"\s*[+-]?[0-9]+(?:\s*/\s*[0-9]+)?\s*", x):
        n, sep, d = x.partition("/")
        return Fraction(integer(n), integer(d) if sep else 1)
    return Fraction(x)


def decimal(n: int) -> str:
    if n < 0:
        return "-" + decimal(-n)
    blocks = []
    while n >= _BASE:
        n, rem = divmod(n, _BASE)
        blocks.append(str(rem).zfill(_BLOCK))
    return str(n) + "".join(reversed(blocks))


def ratio(q: Fraction) -> str:
    n, d = q.numerator, q.denominator
    return decimal(n) if d == 1 else decimal(n) + "/" + decimal(d)


def encode(record) -> str:
    """Pretty JSON for the certificate grammar with unrestricted integers."""
    def render(obj, depth):
        if isinstance(obj, str):
            return json.dumps(obj)
        if type(obj) is int:
            return decimal(obj)
        if isinstance(obj, dict):
            left, right = "{", "}"
            entries = [json.dumps(k) + ": " + render(obj[k], depth+1) for k in sorted(obj)]
        elif isinstance(obj, list):
            left, right = "[", "]"
            entries = [render(v, depth+1) for v in obj]
        else:
            raise TypeError("expected a string, integer, list or mapping")
        if not entries:
            return left + right
        indent = "\n" + "  " * depth
        inner = indent + "  "
        return left + inner + ("," + inner).join(entries) + indent + right

    return render(record, 0) + "\n"


def decode(text: str):
    """Read a JSON record, rejecting duplicate fields."""
    def unique(pairs):
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError("duplicate certificate field")
        return result

    return json.loads(text, parse_int=integer, object_pairs_hook=unique)
