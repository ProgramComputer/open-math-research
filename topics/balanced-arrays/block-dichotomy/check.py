"""Independent checks for d = 3, r = 2. All arithmetic uses Python integers."""
from itertools import product
import json
from math import comb


def overlap(n, k):
    """Classify A,B by intersection and C by how much of A union B it uses."""
    counts = [0] * (n + 1)
    for c in range(max(2*k-n, 0), k+1):
        pairs = comb(n, k) * comb(k, c) * comb(n-k, k-c)
        outside = n - (2*k-c)
        for u in range(max(0, k-outside), min(2*(k-c), k)+1):
            ways = comb(2*(k-c), u) * comb(outside, k-u)
            counts[3*k-c-u] += pairs * ways
    return counts


def sieve(n, k):
    """Exclude triple intersections, then remove all unused rows by inversion."""
    counts = []
    for s in range(n+1):
        unrestricted_support = sum(
            (-1)**j * comb(s, j) * comb(s-j, k-j)**3
            for j in range(min(s, k)+1)
        )
        counts.append(unrestricted_support - sum(comb(s, u)*v for u, v in enumerate(counts)))
    return [comb(n, s) * v for s, v in enumerate(counts)]


def coefficients(n, width, supports):
    return [sum(v * comb(n-s, k)**width for s, v in enumerate(row))
            for k, row in enumerate(supports)]


def brute(n, width):
    rows = [x for x in product(range(2), repeat=3+width)
            if sum(x[:3]) <= 2 and not (any(x[:3]) and any(x[3:]))]
    out = [0] * (n+1)
    for a in product(rows, repeat=n):
        margins = list(map(sum, zip(*a))) if n else [0]*(3+width)
        if min(margins) == max(margins):
            out[margins[0]] += 1
    return out


def check():
    for n in range(6):
        supp = [overlap(n, k) for k in range(n+1)]
        assert supp == [sieve(n, k) for k in range(n+1)]
        for width in (1, 2):
            assert brute(n, width) == coefficients(n, width, supp)
    n = 100
    weights = [overlap(n, k) for k in range(n+1)]
    assert weights == [sieve(n, k) for k in range(n+1)]
    bases = [comb(n-(3*k+1)//2, k) for k in (38, 39, 40)]
    lo, mid, hi = bases
    assert (lo, mid, hi) == (962598, 820, 1)
    assert lo**1160 > 2**600 * mid**2320
    assert lo**1159 <= 2**600 * mid**2318
    for width in range(1, 1161):
        row = coefficients(n, width, weights)
        assert all(row[:41]) and not any(row[41:])
        if row[39]**2 < row[38]*row[40]:
            # Keeping only minimum-support special blocks on the left gives
            # a certificate at this width that propagates to every larger width.
            lower = weights[38][57] * lo**width * weights[40][60]
            assert lower > row[39]**2 and lo > mid**2
            return dict(leading_gap=lower-row[39]**2, n=n, d=3, r=2, first_width_at_index_39=width,
                        bases_at_38_39_40=bases, sufficient_width=1160,
                        gap=row[38]*row[40]-row[39]**2, coefficients=row[:41])
    raise AssertionError("No reversal found")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    print(json.dumps(check(), indent=2))
