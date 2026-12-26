"""Rational interpolation margins and order counts. Python 3.9+."""
from fractions import Fraction as Q
from math import prod


def error(c, h, k):
    radius = Q(c, 2*h)
    assert radius > 2*k-1
    return 10**40*c**12 * radius/(radius-1) * prod(
        Q((2*j+1)**2, 1)/(radius**2-(2*j+1)**2) for j in range(k))


def negative_mass(k):
    squares = [(2*j+1)**2 for j in range(k)]
    return sum(-prod(Q(b, b-a) for b in squares if b != a)
               for a in squares[1::2])


def verify(m, h, k):
    c0 = m + (1 - (m+h) % 2)
    last = c0
    while last + h < 2*m:
        last += 2*h
    orders = list(range(c0-(2*k-1)*h, last+2*k*h, 2*h))
    assert (c0+h) % 2 == 1 and orders[0] >= 3
    assert c0-h <= m and last+h >= 2*m
    assert len(orders) == (last-c0)//(2*h) + 2*k
    # Product and R/(R-1) are decreasing. Only C^12 can grow.
    bound = error(c0, h, k) * Q(last, c0)**12
    mass = negative_mass(k)
    assert bound < Q(1, 10**6) and mass < Q(9, 10)
    print(m, h, k, len(orders), orders[0], orders[-1], float(bound), float(mass))


if __name__ == "__main__":
    for p in range(12, 37):
        verify(2**p, 2**(p-10), 128)
