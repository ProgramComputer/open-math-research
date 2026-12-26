"""Recompute the witness and the scalar certificate with Python 3.8+."""

from fractions import Fraction as Q
from itertools import product


def check_witness():
    mu, h = Q(11, 27), Q(25, 18)
    r, v, c = Q(2, 3), (18, 1), 4
    v2 = sum(i * i for i in v)

    def value_and_gradient(x):
        y = (r * x[0], x[1])
        z = max(0, v[0] * y[0] + v[1] * y[1] - c)
        value = (sum(i * i for i in y) - (1 - mu) * z**2 / v2) / 2
        d = (1 - mu) * z / v2
        return value, (r * (y[0] - d * v[0]), y[1] - d * v[1]), z

    x0 = (Q(12, 13), Q(5, 13))
    assert 0 < r < 1 and 0 < h < 2 and v2 == 325
    assert sum(i * i for i in x0) == 1
    assert value_and_gradient((0, 0)) == (0, (0, 0), 0)
    _, p, z0 = value_and_gradient(x0)
    x1 = tuple(x - h * dx for x, dx in zip(x0, p))
    f1, _, z1 = value_and_gradient(x1)
    assert p == (Q(9392, 38025), Q(42323, 114075))
    assert x1 == (Q(7940, 13689), -Q(10733, 82134))
    assert z0 == Q(97, 13) and z1 == Q(232411, 82134)
    assert f1 == Q(8997939684239, 118392193927800)

    h0 = Q(27, 44)
    assert 0 < h0 < h < 1 / mu
    assert (1 - mu) * (1 - mu * h0) ** 3 == 1 - 3 * mu * h0
    b = h0 / h
    assert b == Q(243, 550)
    first = mu * b / (mu - 1 + (1 - mu * b * h) ** -2) / 2
    second = (1 - h) ** 2 / 2
    assert first == Q(243, 3200) and second == Q(49, 648)
    assert second < first < f1
    print("Gradient at x0 =", *p)
    print("x1 =", *x1)
    print("Gap =", f1)
    print("Scalar ceiling =", first)
    print("Excess =", f1 - first)


def check_identities():
    # Clear denominators in the two-square identity by t*D*(1+A)^2.
    # Each side is polynomial of degree at most 4 in t, 5 in A, and
    # 2 in each of x, p, q. The grid determines every coefficient.
    for t, A, x, p, q in product(range(5), range(6), *([range(3)] * 3)):
        D = A**2 + t * (1 + A)
        y = x - t * p

        def scaled_support(u, du, w, dw):
            # t times the support expression Q(u,w), using t*kappa = 1-A.
            s, d = u - w, du - dw
            return 2 * (t - 1 + A) * dw * s + t * d**2 + (1 - A) * (s**2 - 2 * d * s)

        lhs = D * (1 + A) * (
            A * scaled_support(0, 0, x, p)
            + scaled_support(0, 0, y, q)
            + A * scaled_support(x, p, y, q)
        ) + (t - 1 + A) * A**2 * (1 + A) ** 2 * x**2
        rhs = t * D * ((1 + A) * q + (t * (1 + A) - A) * p - x) ** 2
        rhs += t * (1 + 2 * A - t * (1 + A)) * (D * p - x) ** 2
        assert lhs == rhs, (t, A, x, p, q)

    for t in range(4):  # Univariate cubic identity determined at four points.
        A = 1 - Q(11, 27) * t
        D = A**2 + t * (1 + A)
        assert 729 * (27 * D - 128 * t * A**2) == (27 - 8 * t) * (44 * t - 27) ** 2
    print("Both polynomial identities passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    check_witness()
    check_identities()
