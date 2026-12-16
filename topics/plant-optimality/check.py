"""Exact regressions for the polynomial identities and the optimizer. Python 3."""
from fractions import Fraction as F
from itertools import product


def plant(j, a, x):
    z = x * (x - 1)
    if j == 1:
        return x + z**2 * (a * (z - 3) - F(1, 6))
    return x + z**4 * (a * (2*z - 5) - F(1, 48))


def value(j, a, x):
    return (x - 1)**2 + plant(j, a, x) - x


def gap(j, a, x):
    z = x * (x - 1)
    if j == 1:
        factor = a * (z + 1) - F(1, 6)
    else:
        factor = a * (2*z**3 + 3*z**2 + 4*z + 4) - F(z**2 + 4*z + 12, 48)
    return (x-2)**2 * ((x+1)**2 * factor + F(1, 3))


def objective(w, d, m, v, L, inputs):
    x, total = w, F(0)
    for u in inputs:
        y = x + d + m * (u-v)
        total += (u-1)**2 + y - u
        x = u
    return total + L*x


def check():
    # Degree at most 10 in x and 1 in a. The grid determines each identity.
    for j, a, x in product((1, 2), (1, 3), range(-5, 6)):
        assert value(j, a, x) - value(j, a, 2) == gap(j, a, x)
        assert value(j, a, 1) == 0 and value(j, a, 2) < -a

    tested = 0
    for b in product((F(-1, 2), F(0), F(3, 2)), repeat=5):
        w, d, m, v, L = b
        for n in range(9):
            best = [1-m/2] * n
            if n:
                best[-1] += (1-L)/2
            trial = [F(i-3, 4) for i in range(n)]
            assert objective(*b, trial) - objective(*b, best) == sum(
                (x-y)**2 for x, y in zip(trial, best))
            tested += 1
    print(f"44 polynomial evaluations and {tested} horizon comparisons passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check()
