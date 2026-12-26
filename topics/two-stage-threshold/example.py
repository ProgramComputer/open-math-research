"""Check the third-order example using rational polynomial arithmetic.

Store coefficients in ascending order. Scale the weights by 12r^3, then
the jth moment residual by r^j. Check divisibility by the rate cubic.
"""
from fractions import Fraction as Q
from math import factorial

C = [-12, 24, -19, 6]
weights = {
    0: [-6, 16, -19, 12],
    1: [12, -28, 24],
    3: [-12, 20, -8],
    4: [6, -8, 3],
}


def evaluate(p, x):
    return sum(a * x**i for i, a in enumerate(p))


def positive_quadratic(p):
    a, b, c = p
    return c > 0 and b**2 < 4*a*c


def derivative(p):
    return [i*p[i] for i in range(1, len(p))]


def check():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    assert positive_quadratic(derivative(C))
    assert evaluate(C, 1) < 0 < evaluate(C, Q(3, 2))
    assert positive_quadratic(derivative(weights[0])) and evaluate(weights[0], 1) > 0
    assert all(positive_quadratic(weights[i]) for i in (1, 4))
    assert weights[3][-1] < 0
    assert all(evaluate(weights[3], r) == 0 for r in (1, Q(3, 2)))

    for j in range(5):
        residual = [Q(0)] * (4 + j)
        for node, p in weights.items():
            for m, a in enumerate(p):
                residual[j + m] += a * node**j
        residual[3] -= 12 * factorial(j)
        for i in range(j, -1, -1):
            factor = residual[i + 3] / C[3]
            for m, a in enumerate(C):
                residual[i + m] -= a * factor
        assert not any(residual), (j, residual)
    for j in range(3):
        assert sum(Q(i**j, 2) for i in (0, 1)) == Q(factorial(j), 2**j)
    print("PASS: both rate certificates, all weights positive, moments 0-2 and 0-4")


if __name__ == "__main__":
    check()
