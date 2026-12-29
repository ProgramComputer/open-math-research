"""Independent checks for the binomial occupancy density note, Python 3.10+."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod


def polynomial(d):
    """Process each positive value once. The rows unused at the end take zero."""
    n = len(d)
    states = {(0, 0): 1}
    for value in range(1, max(d) + 1):
        weights = [prod(comb(r, value) for i, r in enumerate(d) if (mask >> i) & 1)
                   for mask in range(1 << n)]
        step = states.copy()
        for (used, deg), count in states.items():
            unused = ((1 << n) - 1) ^ used
            mask = unused
            while mask:
                if weights[mask]:
                    key = used | mask, deg + 1
                    step[key] = step.get(key, 0) + count * weights[mask]
                mask = (mask - 1) & unused
        states = step
    coeff = [0] * (n + 1)
    for (_, deg), count in states.items():
        coeff[deg] += count
    assert sum(coeff) == 2**sum(d)
    return tuple(coeff)


def forest_counts(d):
    """Exhaust every orientation, all leaves before centres, no binomial weights."""
    centres = [i for i, r in enumerate(d) for _ in range(r)]
    counts = [0] * (len(d) + 1)
    for orientation in product((0, 1), repeat=len(centres)):
        incoming = [0] * len(d)
        for c, bit in zip(centres, orientation):
            incoming[c] += bit
        counts[len({v for v in incoming if v})] += 1
    return tuple(counts)


def value(p, t):
    acc = Q(0)
    for c in reversed(p):
        acc = t * acc + c
    return acc


def finite():
    count = 0
    for n in range(1, 5):
        for d in combinations_with_replacement(range(5), n):
            if sum(d) <= 12:
                assert polynomial(d) == forest_counts(d)
                count += 1
    print("Small forest profiles checked directly:", count)
    u = -Q(109, 5000)
    for d, expected, points in [
        ((3, 8, 11, 17), (1, 466899503, 25794885063, 210424689625, 313069339696),
         (-1, -Q(1, 4), -Q(1, 10), u, 0)),
        ((3, 8, 17), (1, 1264122, 62466881, 204704452), (-1, u, -Q(1, 1000), 0)),
    ]:
        p = polynomial(d)
        assert p == expected and len(points) == len(p)
        values = [value(p, x) for x in points]
        assert all(a < b for a, b in zip(points, points[1:]))
        assert all(a * b < 0 for a, b in zip(values, values[1:]))
        print("Coefficients", d, p, "values", *values)


@cache
def block(d):
    """Bracket the stationary point, then use exp B = product (r/(r-z))^r."""
    def derivative_sign(z):
        return prod(r-z for r in d) - z**len(d)

    lo, hi = Q(0), Q(min(d))
    for _ in range(48):
        mid = (lo + hi) / 2
        if derivative_sign(mid) > 0:
            lo = mid
        else:
            hi = mid
    guess = hi.limit_denominator(10**5)
    if derivative_sign(guess) == 0 and lo <= guess <= hi:
        lo = hi = guess
    assert 0 < lo <= hi < min(d) and derivative_sign(lo) >= 0 >= derivative_sign(hi)
    return tuple(prod((r / (r-z))**r for r in d) for z in (lo, hi))


@cache
def scores(d, k):
    """Optimize over prefixes by peeling off the last block."""
    if k == 0:
        return (Q(1), Q(1))
    choices = []
    for start in range(k-1, len(d)):
        prev = scores(d[:start], k-1)
        last = block(d[start:])
        choices.append(tuple(a*b for a, b in zip(prev, last)))
    return tuple(map(max, zip(*choices)))


def profile(d, expected):
    result = [scores(d, k) for k in range(len(d)+1)]
    for (lo, hi), claim in zip(result, expected, strict=True):
        if isinstance(claim, tuple):
            assert claim[0] < lo <= hi < claim[1]
        else:
            assert lo == hi == claim
    ratios = [(b[0]/a[1], b[1]/a[0]) for a, b in zip(result, result[1:])]
    assert all(a[0] > b[1] for a, b in zip(ratios, ratios[1:]))
    print("Exponentiated scores", d, "bounded in thousandths",
          [(int(1000*lo), -int((-1000*hi)//1)) for lo, hi in result])
    return ratios


def rays():
    a = profile((1, 2, 3, 6), [1, Q(524288, 729), (2304, 2368), Q(100000, 27), 4096])
    b = profile((1, 2, 6), [1, Q(65536, 729), 432, 512])
    assert a[1][1] < b[1][0]
    assert 4 * 10**10 < 2**10 * 9**9


def path_tests():
    count = 0
    equality = 0
    for n in range(2, 11):
        for k in range(1, n):
            for acuts in combinations(range(1, n+1), k-1):
                a = (0, *acuts, n+1)
                for bcuts in combinations(range(1, n+1), k+1):
                    b = (0, *bcuts, n+1)
                    j = next(i for i in range(1, k+1) if a[i] >= b[i+1])
                    assert a[j-1] < b[j] < b[j+1] <= a[j]
                    p = a[:j] + b[j+1:]
                    q = b[:j+1] + a[j:]
                    assert len(p) == len(q) == k+2 and p != q
                    for seq in (p, q):
                        assert seq[0] == 0 and seq[-1] == n+1
                        assert all(u < v for u, v in zip(seq, seq[1:]))
                    count += 1
                    equality += int(a[j] == b[j+1])
    print("Path splices", count, "including equal right endpoints", equality)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    finite()
    rays()
    path_tests()
    print("PASS")
