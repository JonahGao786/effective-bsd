"""Im and Shin's four angles, with input data read from arXiv:2609.19085v2.

Supply a local copy of the HTML paper. No tables are bundled. Use
--check to recompute all 48 initial Fourier expansions through degree 150.
The decision uses their Theorem 6.3 and the announced rank theorem.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256
import html
import json
from math import isqrt
from pathlib import Path
import re

from .congruent import squarefree_part
from .numerals import decimal, integer

TABLES_DIGEST = "a43efc8c6bd7c01fa0f50d80a19ee99d3e6aa6c4443e22f3aa4582720fb30d3c"
LABEL = re.compile(r"G_\{([34]);[+,-]+\}\^\{\((-?[12])\)\}")


def _check(flag, message="unexpected paper table format"):
    if not flag:
        raise ValueError(message)


def _tables(data):
    """Extract the TeX alternatives of the math cells, without executing HTML."""
    figures = re.findall(r'<figure id="A\d\.T([2-7])" class="ltx_table">(.*?)</figure>', data, re.S)
    _check([k for k, _ in figures] == list("234567"))
    tables = {}
    for key, body in figures:
        rows = []
        for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", body, re.S):
            row = []
            for cell in re.findall(r"<t[hd]\b[^>]*>(.*?)</t[hd]>", tr, re.S):
                tex = re.sub(r'<math [^>]*alttext="([^"]*)".*?</math>', r"\1", cell, flags=re.S)
                row.append(html.unescape(re.sub(r"<[^>]+>", "", tex)).strip())
            if row:
                rows.append(row)
        tables[int(key)] = rows[1:]
    return tables


def _digest(tables):
    # Match mathematical content while allowing changes to the arXiv page chrome.
    normal = [[[re.sub(r"\s+", "", cell) for cell in row] for row in tables[k]]
              for k in sorted(tables)]
    return sha256(json.dumps(normal, separators=(",", ":")).encode("utf8")).hexdigest()


def _ints(text, size):
    result = tuple(map(int, re.findall(r"-?\d+", text)))
    _check(len(result) == size)
    return result


def _labels(tables):
    labels, slots = {}, {}
    for j, modulus in ((3, 40), (4, 120)):
        twist = None
        for row in tables[j-1]:
            if len(row) == 1:
                twist = {"m": 1, "2m": 2, "-m": -1, "-2m": -2}[row[0].split("=")[1]]
                continue
            label, ell, _, _, classes = row
            match = LABEL.fullmatch(label)
            _check(match and int(match[1]) == j and twist and label not in labels)
            mu = int(match[2])
            ell = abs(int(ell))
            _check(ell == 1 or (ell > 2 and all(ell % p for p in range(2, isqrt(ell)+1))))
            labels[label] = ell
            _check(re.fullmatch(r"\\\{[\d,]+\\\}", classes))
            for m in map(int, re.findall(r"\d+", classes)):
                key = (j, twist, m)
                _check(0 < m < modulus and m % 2 == 1 and key not in slots)
                _check(mu == (twist if m % 4 == 1 else -twist))
                slots[key] = label
    _check(len(labels) == 48)
    return labels, slots


def _vectors(form, maximum, exact):
    """Enumerate the ellipsoid Q <= maximum, or just its boundary."""
    a, b, c, r, s, t = form
    A, B, C = 4*c*a-s*s, 4*c*r-2*s*t, 4*c*b-t*t
    disc = 4*A*C-B*B
    _check(c > 0 and C > 0 and disc > 0, "form is not positive definite")
    bound = 16*c*C*maximum
    xmax = isqrt(bound // disc)
    for x in range(-xmax, xmax+1):
        v = isqrt(bound-disc*x*x)
        for y in range(-((v+B*x)//(2*C)), (v-B*x)//(2*C)+1):
            q0, w = a*x*x+b*y*y+r*x*y, s*x+t*y
            d = w*w+4*c*(maximum-q0)
            u = isqrt(d)
            if exact:
                if u*u != d:
                    continue
                for k in ((u, -u) if u else (0,)):
                    z, remainder = divmod(k-w, 2*c)
                    if not remainder:
                        yield maximum, (x, y, z)
            else:
                for z in range(-((u+w)//(2*c)), (u-w)//(2*c)+1):
                    yield q0+z*(c*z+w), (x, y, z)


def _dot(u, v):
    return u[0]*v[0]+u[1]*v[1]+u[2]*v[2]


def _weight(ell, first, second, v):
    """The two kinds of local weight, as an exact Gaussian integer pair."""
    sign = 1
    if ell != 1:
        a = _dot(first[:3], v) % ell
        if not a:
            if not any(x % ell for x in v):
                return 0, 0
            d = first[3:]
            i = next(i for i in range(3) if d[i] % ell)
            a = (v[i]*pow(d[i], -1, ell)) % ell
            _check(a and all((x-a*b) % ell == 0 for x, b in zip(v, d)),
                   "first-kind exceptional line mismatch")
        sign = 1 if pow(a, (ell-1)//2, ell) == 1 else -1
    u2, u3, u5 = second
    if u2:
        sign *= (0, 1, 0, -1)[_dot(u2, v) % 4]
    if u3:
        sign *= (0, 1, -1)[_dot(u3, v) % 3]
    if u5:
        return ((0, 0), (sign, 0), (0, sign), (0, -sign), (-sign, 0))[_dot(u5, v) % 5]
    return sign, 0


def _expansion(tex):
    """Parse the independent q-series in Appendix C, including implicit zeros."""
    terms = tex.split(r"\allowbreak")
    _check(terms.pop() == "+O(q^{151})")
    result = [(0, 0)] * 151
    last = 0
    for term in terms:
        m = re.fullmatch(r"([+-]?\d+)(i?)q(?:\^\{(\d+)\})?", term)
        _check(m)
        value = int(m[1])
        degree = int(m[3] or 1)
        _check(last < degree <= 150)
        result[degree] = (0, value) if m[2] else (value, 0)
        last = degree
    return result


@dataclass(frozen=True)
class Answer:
    squarefree: int
    scale: int
    odd_part: int
    sign: int
    label: str | None
    coefficient: tuple[int, int] | None

    @property
    def congruent(self):
        return self.sign == -1 or self.coefficient == (0, 0)


class ImShin:
    """Validated data and independent enumeration for cosines ±3/5 and ±4/5."""

    def __init__(self, paper: Path | str):
        tables = _tables(Path(paper).read_text(encoding="utf8"))
        _check(_digest(tables) == TABLES_DIGEST, "tables differ from arXiv:2609.19085v2")
        self.ell, self.slots = _labels(tables)
        self.terms = {name: [] for name in self.ell}
        self.reference = {}
        for j in (3, 4):
            label = None
            for head, c, q, w, *chars in tables[j+1]:
                if head:
                    label = head.splitlines()[0]
                    _check(label in self.terms and not self.terms[label])
                if j == 3:
                    chars.insert(1, "1")
                first = None if w == "1" else _ints(w, 6)
                _check(len(chars) == 3 and (first is None) == (self.ell[label] == 1))
                second = tuple(None if t == "1" else _ints(t, 3) for t in chars)
                self.terms[label].append((int(c), _ints(q, 6), first, second))
            for label, expansion in tables[j+3]:
                _check(label in self.terms and label not in self.reference)
                self.reference[label] = _expansion(expansion)
        _check(self.terms.keys() == self.reference.keys() and all(self.terms.values()))

    def _sum(self, label, m, exact):
        ell = self.ell[label]
        values = [(0, 0)] * (1 if exact else m+1)
        for c, form, first, second in self.terms[label]:
            for q, v in _vectors(form, ell*m, exact):
                if not q or q % ell:
                    continue
                i = 0 if exact else q//ell
                x, y = _weight(ell, first, second, v)
                a, b = values[i]
                values[i] = a+c*x, b+c*y
        return values

    def coefficient(self, label, m):
        if type(m) is not int or m < 1:
            raise ValueError("positive integer index required")
        return self._sum(label, m, True)[0]

    def check(self):
        """Recompute both tables, counting all positive coefficients including zeros."""
        nonzero = 0
        for label, expected in self.reference.items():
            got = self._sum(label, 150, False)
            for m in range(1, 151):
                _check(got[m] == expected[m],
                       f"{label}, degree {m}: expected {expected[m]}, computed {got[m]}")
                nonzero += got[m] != (0, 0)
        return {"forms": len(self.terms), "summands": sum(map(len, self.terms.values())),
                "coefficients": len(self.terms)*150, "nonzero": nonzero}

    def analyze(self, n, s):
        """Use the row for the full signed twist and the coefficient at its odd part."""
        if type(s) is not int or abs(s) not in (3, 4):
            raise ValueError("s must be ±3 or ±4")
        d, scale = squarefree_part(n)
        e = 1 if d % 2 == 0 else 0
        m, tau = d >> e, (1 if s > 0 else -1) << e
        label = self.slots.get((abs(s), tau, m % (40 if abs(s) == 3 else 120)))
        if label is None:
            return Answer(d, scale, m, -1, None, None)
        return Answer(d, scale, m, 1, label, self.coefficient(label, m))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", type=Path, help="saved arXiv v2 HTML page")
    parser.add_argument("n", nargs="?", type=integer)
    parser.add_argument("s", nargs="?", type=integer, help="cosine numerator over 5")
    parser.add_argument("--check", action="store_true", help="compare with Appendix C")
    args = parser.parse_args()
    if (args.n is None) != (args.s is None) or (not args.check and args.n is None):
        parser.error("supply both n and s or use --check")
    try:
        forms = ImShin(args.paper)
        if args.check:
            print("Matched Appendix C", forms.check())
        if args.n is not None:
            ans = forms.analyze(args.n, args.s)
            print("yes" if ans.congruent else "no")
            print("squarefree part", decimal(ans.squarefree), "sign", ans.sign)
            if ans.label:
                print(ans.label, "at", decimal(ans.odd_part), "real and imaginary parts",
                      *(decimal(x) for x in ans.coefficient))
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
