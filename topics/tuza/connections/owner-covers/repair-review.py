from fractions import Fraction as F
from itertools import combinations_with_replacement as pairs, product


def expectation(i, j, p, a):
    # signed ID means success when that bit is positive / negative respectively
    l = list(range(1, i))
    r = (
        list(range(1, p + 1))
        + [-q for q in range(p + 1, p + a + 1)]
        + list(range(i, i + j - 1 - p - a))
    )
    assert len(r) == j - 1
    k = i + j - 2 - p - a
    sm = 0
    for bits in product([1, -1], repeat=k):
        du, dv = [1 + sum(bits[abs(x) - 1] * x > 0 for x in s) for s in (l, r)]
        sm += (1 if min(du, dv) == 1 else F(4, 5)) * F(1, max(du, dv))
    return sm / 2**k


z = [None, F(1, 6), F(7, 120), 0]
base, red = F(3, 8), F(3, 80)
for i, j in pairs(range(1, 4), 2):
    v = [
        min(
            expectation(i, j, p, a)
            for p in range(i)
            for a in range(min(i - 1 - p, 1 - r) + 1)
        )
        for r in range(2)
    ]
    assert v[0] >= base + z[i] + z[j] and v[1] >= base + z[i] + z[j] + red
    print(i, j, *v)
for i in range(1, 4):
    z0 = F(1, 2) - (i * (base / 2 + z[i]) + (red / 2 if i == 3 else 0)) / 4
    h = (4 - F(i, 2)) / 7
    assert z0 < h
    if i == 2:
        assert 4 * (h - z0) > F(1, 7)
    print(i, z0, h, h - z0)
