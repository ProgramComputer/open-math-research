"""Exact arithmetic for the independent review. Run with Python 3."""
from fractions import Fraction as Q
from itertools import combinations

mu = Q(11, 27)
a = 1 - mu
h = Q(25, 18)
target = Q(243, 3200)


def dot(x, y):
    return sum(xi * yi for xi, yi in zip(x, y))


def matrix(x):
    return Q(2, 3) * x[0], x[1]


def witness():
    v = 18, 1
    start = Q(12, 13), Q(5, 13)
    assert dot(start, start) == 1
    y0 = matrix(start)
    assert y0 == (Q(8, 13), Q(5, 13))
    hinge = max(0, dot(v, y0) - 4)
    assert hinge == Q(97, 13)
    gradient_g = tuple(yi - a * hinge * vi / dot(v, v)
                       for yi, vi in zip(y0, v))
    gradient_F = matrix(gradient_g)  # The matrix is symmetric.
    assert gradient_F == (Q(9392, 38025), Q(42323, 114075))
    step = tuple(xi - h * pi for xi, pi in zip(start, gradient_F))
    y1 = matrix(step)
    assert y1 == (Q(15880, 41067), Q(-10733, 82134))
    hinge = max(0, dot(v, y1) - 4)
    assert hinge == Q(232411, 82134)
    value = (dot(y1, y1) - a * hinge**2 / dot(v, v)) / 2
    assert value == Q(8997939684239, 118392193927800)
    assert value - target == Q(120519325547, 1894275102844800) > 0
    print("Composition gap", value)
    print("Excess over scalar maximum", value - target)


def identities():
    # Homogeneous quadratic forms agree if they agree on e_i and e_i + e_j.
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    tests = basis + [tuple(u + v for u, v in zip(i, j))
                     for i, j in combinations(basis, 2)]
    # After clearing denominators all identities have degree <= 6 in t.
    # Seven distinct values prove the identities for every t.
    for i in range(7):
        t = h * i / 6
        b = 1 - mu * t
        D = 1 - a * b**2
        E = 1 + 2 * b - t * (1 + b)
        assert E == 3 - 2 * (1 + mu) * t + mu * t**2
        assert 128 * (2 * h * target * D - t * mu * b**2) == (
            (4 * b - 3)**2 * (8 * b + 3))
        for x, u, w in tests:
            y = x - t * u
            A = 2 * w * y - w**2 - mu * y**2
            B = (2 * u * x - u**2 - mu * x**2
                 - 2 * a * w * (x - y) - (u - w)**2
                 - mu * (x - y)**2 + 2 * mu * (u - w) * (x - y))
            lhs = mu * D * (1 + b) * (A + b * B)
            rhs = (a * mu**2 * b**2 * (1 + b)**2 * x**2
                   - mu * D * ((1 + b) * w - x - (b - t * (1 + b)) * u)**2
                   - E * (D * u - mu * x)**2)
            assert lhs == rhs
            assert (2 - t) * A + (t - 1) * B == (
                a * (1 - t)**2 * x**2 - (w - (2 - t) * x + u)**2
                + E * (u - x)**2)
    print("Both completed squares identities and scalar factorization passed")


def scalar():
    h0 = Q(27, 44)
    b = 1 - mu * h0
    assert a * b**3 == 1 - 3 * mu * h0
    alpha2 = h0 / h
    assert alpha2 == Q(243, 550)
    assert alpha2 * mu / (mu - 1 + b**(-2)) / 2 == target
    assert target - (1 - h)**2 / 2 == Q(83, 259200) > 0
    threshold = Q(11, 32)
    u = 1 - a * max(0, 1 - threshold)
    y = 1 - h0 * u
    f = (y**2 - a * max(0, y - threshold)**2) / 2
    assert (u, y, f) == (Q(11, 18), Q(5, 8), Q(11, 64))
    assert alpha2 * f == target
    print("Scalar maximum and conjectured value at lower bound zero", target)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    witness()
    identities()
    scalar()
