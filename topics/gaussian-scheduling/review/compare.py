"""Rational bounds on the change in Gaussian risk, Proposition 5.

The integrals are over the positive quadrant of the modified square.
No floating-point constants or external libraries are used.
"""
from fractions import Fraction as Q
from math import comb, factorial


def min_moment(b, i, j):
    """Integrate x^(2i) y^(2j) min(x^2,y^2) by splitting at y=x."""
    return b ** (2*i + 2*j + 4) / (2*i + 2*j + 4) * (
        Q(1, 2*i + 3) + Q(1, 2*j + 3))


def code_moment(b, c, i, j):
    """Integrate x^(2i) y^(2j) (x-c)^2 after exchange symmetry."""
    def power(k):
        return b**(k+1) / (k+1)
    return (power(2*i+2) - 2*c*power(2*i+1) + c*c*power(2*i)) * power(2*j)


def taylor(n, moment):
    return sum(Q((-1)**k, 2**k * factorial(k)) * sum(
        comb(k, i) * moment(i, k-i) for i in range(k+1)) for k in range(n+1))


def main():
    b, c = Q(5, 3), Q(2, 3)
    old = taylor(11, lambda i, j: min_moment(b, i, j))
    new = taylor(10, lambda i, j: code_moment(b, c, i, j))
    improvement = old - new
    assert improvement > Q(966, 10000)
    assert 1 - Q(7, 11)*(1+improvement) < Q(3022, 10000)
    print("PASS. Quadrant improvement without normalization >", Q(966, 10000))
    print("PASS. Expected sum of squared errors < 0.3022")


if __name__ == "__main__":
    main()
