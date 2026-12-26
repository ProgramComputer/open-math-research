"""Enumerate a finite affine subdivision exactly for small constant-rate devices."""
from fractions import Fraction as F
from itertools import combinations, product


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


def cuts(n, B, r, U):
    """Yield (a, C) for a·(d-q) <= C. The release limit equals B."""
    for i in range(n):
        for j in range(i + 1, n + 1):
            for terms in product(((1, 0), (r, 0), (0, U)), repeat=j-i):
                a, c = zip(*terms)
                if any(a):
                    yield (0,)*i + a + (0,)*(n-j), B + sum(c)


def undominated(forms, corners):
    # Equal corner values mean equality throughout the box.
    seen = {tuple(f[0] + dot(f[1:], x) for x in corners): f for f in forms}
    for u, f in seen.items():
        if not any(all(a <= b for a, b in zip(u, v)) for v in seen if u != v):
            yield f


def intersect(rows):
    """Solve T equations with rows (constant, slopes). Skip singular systems."""
    for i in range(len(rows)):
        k = next((j for j in range(i, len(rows)) if rows[j][i+1]), None)
        if k is None:
            return None
        rows[i], rows[k] = rows[k], rows[i]
        p = [F(a) / rows[i][i+1] for a in rows[i]]
        rows = [p if j == i else [a - row[i+1]*b for a, b in zip(row, p)]
                for j, row in enumerate(rows)]
    return tuple(-row[0] for row in rows)


def vertices(lo, hi, offline):
    """Include every cell vertex, even if several maximizing forms tie."""
    n = len(lo)
    zero = (F(0),)*n
    peak = {(F(0),) + zero}
    walls = set()
    for i, bounds in enumerate(zip(lo, hi)):
        unit = zero[:i] + (F(1),) + zero[i+1:]
        peak.add((F(0),) + unit)
        for b in bounds:
            walls.add((-b,) + unit)
    value = {(F(0),) + zero}
    for a, C in offline:
        value.add(tuple(F(z)/sum(a) for z in (-C,) + a))
    corners = list(product(*zip(lo, hi)))
    for i in range(1, n+1):
        for forms in peak, value:
            # Fix the unseen suffix to lo before taking pairwise ties.
            finished = [(f[0] + dot(f[i+1:], lo[i:]),) + f[1:i+1] + zero[i:]
                        for f in forms]
            for f, g in combinations(undominated(finished, corners), 2):
                row = tuple(a - b for a, b in zip(f, g))
                if any(row[1:]):
                    t = next(z for z in row if z)
                    walls.add(tuple(z/t for z in row))
    points = set()
    for rows in combinations(walls, n):
        x = intersect(list(rows))
        if x and all(l <= z <= h for l, z, h in zip(lo, x, hi)):
            points.add(x)
    assert set(corners) <= points
    return sorted(points)


def simulate(B, r, U, x, purchases):
    """Check the physical balance directly with overflow and optional curtailment."""
    b = B
    for d, q in zip(x, purchases, strict=True):
        assert q >= 0 and d - q <= B
        if q < d:
            b -= d - q
        else:
            b += min(B-b, U, r*(q-d))
        assert 0 <= b <= B


def check(label, lo, hi, B, r, U, expected, online=None):
    lo, hi = tuple(map(F, lo)), tuple(map(F, hi))
    n = len(lo)
    online = U if online is None else online
    off = set(cuts(n, B, r, U))
    on = set(cuts(n, B, r, online))
    records = []
    best, witness = [F(1), F(1)], [None, None]
    for x in vertices(lo, hi, off):
        D, V = [], []
        for i in range(1, n+1):
            path = x[:i] + lo[i:]
            D.append(max(F(0), *path))
            V.append(max(F(0), max((dot(a, path)-C)/sum(a) for a, C in off)))
            simulate(B, r, U, path, [V[-1]]*n)
        records.append((x, D, V))
        for a, C in on:
            N, Z, H = dot(a, x)-C, dot(a, V), dot(a, D)
            for j, (num, den) in enumerate(((N, Z), (H-Z, H-N))):
                assert den >= 0 and (den or num <= 0)
                if den and num/den > best[j]:
                    best[j], witness[j] = num/den, x
    assert tuple(best) == expected
    p, s = best
    for x, D, V in records:
        cost = [p*v for v in V]
        saving = [d - (d-v)/s for d, v in zip(D, V)]
        simulate(B, r, online, x, cost)
        simulate(B, r, online, x, saving)
        assert max(cost) <= p*V[-1]
        assert D[-1] - V[-1] <= s*(D[-1] - max(saving))
    paths = ["(" + ",".join(map(str, x)) + ")" if x else "floor" for x in witness]
    print(f"{label:18} {len(records):3} vertices   peak {p} {paths[0]}   reduction {s} {paths[1]}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    half = F(1, 2)
    box = ((2, 1, 1), (3, F(5, 4), 3), 1, half)
    check("both recharge", *box, half, (F(70, 53), F(39, 22)))
    check("offline only", *box, half, (F(11, 8), 2), online=0)
    check("neither", *box, 0, (F(4, 3), 2))
    check("net surplus", (2, -2, 1), (3, 0, 3), 1, half, half, (F(6, 5), F(4, 3)))
    check("fixed valley", (2, 1, 1), (3, 1, 3), 1, half, half, (F(25, 19), F(5, 3)))
    check("zero capacity", (-2, -2, 0), (0, 2, 1), 0, half, half, (1, 1))
    check("single slot", (-2,), (2,), 1, half, half, (1, 1))
    for B, factors in [(3, (3, F(23, 12))), (F(5, 2), (F(9, 4), F(41, 20))),
                       (1, (F(15, 11), 3))]:
        check(f"positive box B={B}", (1,)*3, (4,)*3, B, 1, B, factors)
