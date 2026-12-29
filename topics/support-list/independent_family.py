"""Prove the seven coefficient identities by rational evaluation, Python 3.8+.

Each side is a polynomial of known degree. Evaluation at one more distinct
input than this bound proves identity. The coefficient tuples below are
transcribed from the proposed manuscript, lowest powers first.
"""

from fractions import Fraction
from math import comb, prod


gain_coeffs = [
    (99792000, 700333200, 2078295660, 3413201580, 3399406965,
     2106248220, 794202750, 166905000, 14990625),
    (2268000, 12957720, 29501760, 34306530, 21534690, 6940950, 900750),
    (36288, 151476, 220608, 132240, 27900),
    (420, 978, 450),
    (3,),
]
endpoint_coeffs = [
    (4330972800, 7136748720, 5092188372, 2056916488, 514899521,
     81852880, 8074538, 452152, 11009),
    (53672457600, 74679765120, 45411545220, 15762609100, 3415931225,
     473273080, 40939130, 2021500, 43625),
]


def check(coeffs, bound, x, value):
    if len(coeffs) > bound + 1 or min(coeffs) <= 0:
        raise ArithmeticError("Invalid coefficient certificate")
    if sum(c * x**i for i, c in enumerate(coeffs)) != value:
        raise ArithmeticError((coeffs, x, value))


def gain(h, ell):
    b = 6 * ell - 4
    # Count by the total number t of new hits instead of expanding
    # either numerator or denominator polynomial.
    numerator = sum(comb(6, t) * comb(b, ell + h - t)
                    for t in range(h + 1, min(6, ell + h) + 1))
    return Fraction(numerator, comb(b, ell))


def probability(n, m, s, needed):
    return Fraction(sum(comb(s, i) * comb(n - s, m - i)
                        for i in range(needed, m + 1)), comb(n, m))


def main():
    for h, coeffs in enumerate(gain_coeffs, 1):
        r = 6 - h
        # Clearing the two denominators leaves degree at most 2r.
        for x in range(2 * r + 1):
            scale = prod(5 * y - 3 + i for y in (x + 1, x + 2) for i in range(r))
            diff = scale * (gain(h, x + 1) - gain(h, x + 2))
            check(coeffs, 2 * r, x, diff)
        print("Gain identity", h, "passed at", 2 * r + 1, "points")
    # Probabilities of patterns on at most eight marked sites have
    # degree at most eight after multiplying by n(n-1)...(n-7).
    for x in range(9):
        m = x + 6
        n = 6 * m + 1
        scale = prod(range(n - 7, n + 1))
        winner = probability(n, m, n - 8, m - 1)
        others = [probability(n, m, 5, 1), probability(n, m, n - 3, m)]
        for coeffs, other in zip(endpoint_coeffs, others):
            check(coeffs, 8, x, scale * (winner - other))
    print("Both endpoint identities passed at nine points each")


if __name__ == "__main__":
    main()
