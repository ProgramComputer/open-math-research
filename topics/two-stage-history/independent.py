"""Check the two history bounds in exact arithmetic using Python 3.8+."""

from fractions import Fraction
from math import ceil, comb


def coefficients(m, upper):
    """Include the boundary value c[m] for the last difference."""
    if upper:
        n = m - 12
        c = [0] * n + [(-1) ** (n + j) * j * (12 - j) for j in range(13)]
        assert [i for i, v in enumerate(c) if v] == list(range(m - 11, m))
    else:
        c = [(m - i) * (2 * m - i) for i in range(m + 1)]
    assert len(c) == m + 1 and c[-1] == 0
    return c


def forms(c):
    norm = sum((i + 1) * v**2 for i, v in enumerate(c[:-1]))
    step = sum((i + 1) * (i + 2) * (v - w) ** 2
               for i, (v, w) in enumerate(zip(c, c[1:])))
    return norm, step


def moments(c):
    """Independently integrate q(y)^2 and y q(y)^2 against y exp(-y).

    The j-th entry of q is the coefficient of y^j / j! in the Laguerre
    expansion. The two moments of y^(a+b)/(a! b!) are consecutive factorial
    ratios. The calculation uses neither orthogonality nor the step formula.
    """
    m = len(c) - 1
    q = [(-1) ** j * sum(c[i] * comb(i + 1, j + 1) for i in range(j, m))
         for j in range(m)]
    norm = step = 0
    for a, va in enumerate(q):
        for b, vb in enumerate(q):
            term = va * vb * comb(a + b, a) * (a + b + 1)
            norm += term
            step += (a + b + 2) * term
    return norm, step


def differences(values):
    """Newton coefficients in the basis binom(m - 256, j)."""
    result = []
    while values:
        result.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return result


def trial(upper):
    # The degree bounds for the gaps are explained in independent.md.
    degree = 2 if upper else 6
    name = "upper" if upper else "lower"
    gaps = []
    for m in range(256, 256 + degree + 1):
        c = coefficients(m, upper)
        norm, step = forms(c)
        assert norm > 0
        gaps.append(13 * step - 50 * m * norm if upper else
                    48 * norm - 13 * m * step)
        if m == 256:
            assert moments(c) == (norm, step)
            quotient = Fraction(step, norm)
            print(f"{name} at m = 256, norm = {norm}, step = {step}, ratio = {quotient}")
    coeffs = differences(gaps)
    assert coeffs[0] > 0 and min(coeffs) >= 0
    print(f"{name} gap, Newton coefficients = {coeffs}")
    return quotient


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are active.")
    lower = trial(False)
    upper = trial(True)
    assert Fraction(50, 13) / Fraction(48, 13) == Fraction(25, 24)
    assert upper / lower > Fraction(25, 24) * 256**2
    print(f"m = 256, ratio of quotients = {upper / lower}, k >= {ceil(upper / lower)}")
    print("PASS")
