"""Exact finite checks of identities in strip.md, using only Python's standard library."""

from fractions import Fraction as F


# Coefficients from constant to leading term. No root approximations.
def add(a, b):
    return [
        (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
        for i in range(max(len(a), len(b)))
    ]


def mul(a, c):
    return [x * c for x in a]


def der(a):
    return [i * a[i] for i in range(1, len(a))]


def moment(j, edge=False):
    return F(1 if edge else F(1, j + 1)) if j % 2 == 0 else F(0)


def prod(a, b):
    return sum(v * w * moment(i + j) for i, v in enumerate(a) for j, w in enumerate(b))


def divided(a, edge=False):
    return [
        sum(a[j] * moment(j - i - 1, edge) for j in range(i + 1, len(a)))
        for i in range(len(a) - 1)
    ]


def equal(a, b):
    assert not any(add(a, mul(b, -1))), (a, b)


def c(i):
    return (i + 1) * (i + 2) // 2


def test():
    N = 32
    P = [[F(1)], [F(0), F(1)]]
    for j in range(1, N):
        P.append(mul(add([0] + mul(P[-1], 2 * j + 1), mul(P[-2], -j)), F(1, j + 1)))
    S = [divided(p) for p in P]
    for j in range(1, N + 1):
        i = j - 1
        D = der(P[j])
        equal(D, add(mul(P[i], 2 * i + 1), der(P[j - 2]) if i >= 2 else []))
        assert prod(D, D) == sum(D) == c(i)
        parity = [F(0), F(1)] if j % 2 else [F(1)]
        assert prod(D, parity) == 0
        for edge in [False, True]:
            R = divided(D, edge)
            left = add(R, [0, 0] + mul(R, -1))
            if edge:
                right = add(mul(parity, c(i)), [0] + mul(D, -1))
            else:
                right = add(mul(add(S[j - 1], [0] + mul(S[j], -1)), j), parity)
            equal(left, right)
        for z in [F(-1, 3), F(0), F(1, 2), F(29, 30)]:
            vals = [
                sum(a * z**k for k, a in enumerate(p))
                for p in [P[j - 1], P[j], S[j - 1], S[j]]
            ]
            a, b, u, v = vals
            assert j * (a * v - b * u) == 1
            for A, B in [(a, b), (u, v), (a - 2 * u, b - 2 * v)]:
                H = ((2 * j + 1) * z * B - j * A) / (j + 1)
                assert ((j + 1) * (B - z * H)) ** 2 + (j + 1) ** 2 * (
                    1 - z * z
                ) * H**2 == (j * (A - z * B)) ** 2 + (j + 1) ** 2 * (
                    1 - z * z
                ) * B**2
    print("Legendre degrees 1 to", N, "passed")
    for n in range(1, 513):
        J = range(2, n + 1, 2)
        m = n // 2
        assert sum(n - j + 1 for j in J) == n * n // 4
        assert sum((n - j + 1) * (j - 1) for j in J) == (
            m * (m + 1) * (2 * m + 1) // 3 if n % 2 else m * (2 * m * m + 1) // 3
        )
        assert sum(F((2 * j + 1) * c(n - j), c(n) - c(n - j)) for j in J) < F(c(n), 2)
    print("Summation for n=1 through 512 passed")


if __name__ == "__main__":
    test()
