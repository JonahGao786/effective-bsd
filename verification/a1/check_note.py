#!/usr/bin/env python3
"""Exact checks for the finite table and the rational example in the A1 note.

Only integer pairs and fractions enter these checks. The odd prime formula
and the analytic continuation are separate mathematical steps.
"""
from fractions import Fraction
from itertools import product

GAUSSIAN_UNITS = [(1, 0), (0, 1), (-1, 0), (0, -1)]
GRID = list(product(range(4), repeat=2))


def require(test, detail):
    if not test:
        raise ValueError(detail)


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c - b*d, a*d + b*c)


def primary(z):
    """Check divisibility of z - 1 by 2 + 2i in Z[i]."""
    a, b = z
    return (a - 1 + b) % 4 == 0 and (b - a + 1) % 4 == 0


def weight(z, even):
    a, b = z
    n = a*a + b*b
    if n % 2 == 0:
        return (0, 0)
    candidates = [u for u in GAUSSIAN_UNITS if primary(mul(u, z))]
    require(len(candidates) == 1, z)
    x, y = candidates[0]
    if even and n % 8 == 5:
        return (-x, -y)
    return (x, y)


def transform(freq, even):
    r, s = freq
    values = [mul(weight((a, b), even), GAUSSIAN_UNITS[(r*a+s*b) % 4])
              for a, b in GRID]
    return tuple(map(sum, zip(*values)))


def main():
    for x, y in GRID:
        require(transform((x-y, x+y), False) == mul((4, 4), weight((x, y), False)),
                ('rotated character', x, y))
        if (x+y) % 2:
            require(transform((x, y), False) == (0, 0), ('support', x, y))
        require(transform((x, y), True) == mul((0, 4), weight((x, y), True)),
                ('even character', x, y))
    print("Verified 16 rotated values, 8 support zeros and 16 even values.")
    for d in (5, 6, 7):
        e = d if d % 2 else d//2
        crt = (-1)**((e-1)//2)
        if d % 2:
            factor = crt * (-1)**((e*e-1)//8)
            power = mul((0, -1), mul((factor, factor), (1, 1)))
            require(power == (-2, 0), (d, power))
        else:
            require(mul((0, -1), (0, crt)) == (-1, 0), d)
    print("Poisson multipliers after removing 1/(M^2 t^2) are -2, -1, -2.")
    x, y, d, s = Fraction(25, 4), Fraction(75, 8), 5, 3
    require(y*y == x*(x*x-d*d) and y != 0, 'curve equation')
    a, b, c = (s * q / abs(y) for q in (abs(x*x-d*d), 2*d*abs(x), x*x+d*d))
    require((a, b, c) == (Fraction(9, 2), 20, Fraction(41, 2)), 'triangle')
    require(min(a, b, c) > 0 and a*a+b*b == c*c and a*b/2 == d*s*s == 45, 'area')
    print(f"Right triangle ({a}, {b}, {c}) has area {a*b/2}.")


if __name__ == "__main__":
    main()
