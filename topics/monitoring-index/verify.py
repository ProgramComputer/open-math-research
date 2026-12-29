"""Check the monitoring counterexample in the accompanying manuscript.

Run with Python 3.10 or later, without -O. All decisions use rational values.
Indices in the code are zero-based. The manuscript numbers states from 1.
"""
from fractions import Fraction as F
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O, since this certificate uses assertions.")

I = range(3)
P = [[F(a, 100) for a in row] for row in ((2, 27, 71), (88, 2, 10), (98, 1, 1))]
assert all(sum(row) == 1 and min(row) >= F(1, 100) for row in P)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def powers():
    matrices = [[[F(i == j) for j in I] for i in I]]
    for _ in range(5):
        last = matrices[-1]
        matrices.append([[dot(row, col) for col in zip(*P)] for row in last])
    return matrices


X = powers()


def ln_bounds(y):
    """For 1 <= y <= 2, use the first 10 terms plus a geometric tail."""
    assert 1 <= y <= 2
    u = (y - 1) / (y + 1)
    lo = sum(2 * u**k / k for k in range(1, 21, 2))
    hi = lo + 2 * u**21 / (21 * (1 - u * u))
    return lo, hi


LN2_LO, LN2_HI = ln_bounds(F(2))


def neg_log2(x):
    assert 0 < x <= 1
    shift = 0
    while x < 1:
        x *= 2
        shift += 1
    lo, hi = ln_bounds(x)
    return shift - hi / LN2_LO, shift - lo / LN2_HI


def linear(coeff, intervals):
    """Exact enclosure of a linear combination of rational intervals."""
    lo = hi = F(0)
    for a, (b, c) in zip(coeff, intervals, strict=True):
        assert b <= c
        lo += min(a * b, a * c)
        hi += max(a * b, a * c)
    return lo, hi


@lru_cache(None)
def cost(k, i, kind):
    x = X[k][i]
    if kind == "Shannon":
        return linear(x, map(neg_log2, x))
    assert kind == "Quadratic"
    y = 1 - dot(x, x)
    return y, y


def inverse(A):
    """Gauss-Jordan elimination on the augmented matrix [A | I]."""
    M = [row + E for row, E in zip(A, X[0], strict=True)]
    for i in I:
        assert M[i][i]
        M[i] = [v / M[i][i] for v in M[i]]
        for j in I:
            if i != j:
                M[j] = [v - M[j][i] * w for v, w in zip(M[j], M[i], strict=True)]
    assert [row[:3] for row in M] == X[0]
    return [row[3:] for row in M]


def coeff(i, d):
    return [F(d)] + [F(i == j) - X[d][i][j] for j in (1, 2)]


def activation_rate(d, w):
    """Check the stationary flow at each first age and count last ages."""
    assert min(w) > 0 and dot(w, d) == 1
    for j in I:
        assert sum(w[i] * X[d[i]][i][j] for i in I) == w[j]
    rate = sum(w)
    expected = {
        (4, 1, 4): F(8594676813403, 32382351766528),
        (4, 1, 3): F(815410087503, 3110938181878),
    }
    assert rate == expected[d]
    print("  stationary activation rate", rate)


def rounded(price, d, z):
    """Check the separate rounded upper and lower comparisons for quadratic cost."""
    scale = 10**10
    g = F(round(z[0] * scale) + 10, scale)
    h = [F(0)] + [F(round(b * scale), scale) for b in z[1:]]
    gain = g + F(1, 10**7)
    bias = h[:2] + [h[2] + F(1, 10000)]
    assert z[0] < g < gain
    for i in I:
        total = price
        for k in range(1, 6):
            x = X[k][i]
            total += 1 - dot(x, x)
            if k == d[i]:
                assert total - k * g + dot(x, h) <= h[i]
            if i != 2 or k != d[i]:
                assert total - k * gain + dot(x, bias) >= bias[i]
        v, w = X[4][i], X[5][i]
        assert 1 - dot(w, w) - gain + dot(w, bias) - dot(v, bias) > 0
    print("  rounded gain bounds", g, gain)


def check(kind, price, d):
    def total(i, k):
        terms = [(price, price)] + [cost(r, i, kind) for r in range(1, k + 1)]
        return linear([1] * (k + 1), terms)

    # The chosen waits determine g, h_2, h_3 exactly, with h_1 = 0.
    # Only the right hand sides need intervals for the Shannon case.
    B = [coeff(i, d[i]) for i in I]
    inv = inverse(B)
    rhs = [total(i, d[i]) for i in I]
    z = [linear(row, rhs) for row in inv]
    gaps, tails = [], []
    for i in I:
        for k in range(1, 5):
            if k != d[i]:
                gaps.append(total(i, k)[0] - linear(coeff(i, k), z)[1])
        v = [a - b for a, b in zip(coeff(i, 5), coeff(i, 4), strict=True)]
        tails.append(cost(5, i, kind)[0] - linear(v, z)[1])

    print(kind, price, d)
    print("  approximate solution", [round(float(a), 6) for a, _ in z])
    print("  floors of minimum lower bounds in millionths",
          min(gaps) * 10**6 // 1, min(tails) * 10**6 // 1)
    assert all(0 <= y - x < F(1, 10**8) for x, y in z)
    assert len(gaps) == 9 and len(tails) == 3
    assert min(gaps + tails) > F(1, 10000)
    activation_rate(d, inv[0])
    if kind == "Quadratic":
        assert all(a == b for a, b in z)
        rounded(price, d, [a for a, _ in z])
    return z


if __name__ == "__main__":
    assert X[3][2] == [F(x, 10**6) for x in (916838, 22581, 60581)]
    assert X[4][2] == [F(x, 10**8) for x in (9757742, 24860369, 65381889)]
    pi = [F(x, 4916) for x in (2423, 686, 1807)]
    assert sum(pi) == 1 and [dot(pi, c) for c in zip(*P)] == pi
    print("Reversal belief", [str(x) for x in X[3][2]])
    for kind, low, high in [("Shannon", F(29, 50), F(63, 100)),
                            ("Quadratic", F(43, 200), F(47, 200))]:
        assert 0 < low < high
        check(kind, low, (4, 1, 4))
        check(kind, high, (4, 1, 3))
    print("PASS")
