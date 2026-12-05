from collections import Counter
from itertools import combinations
from functools import lru_cache
from math import comb
from pathlib import Path


def edge_sets(n):
    edges = [(2 * i, 2 * i + 1) for i in range(n)]
    edges.extend((2 * i + r, 2 * i + r + 2) for i in range(n - 1) for r in (0, 1))
    for k in (1, 2, 3):
        for es in combinations(edges, k):
            vertices = set().union(*map(set, es))
            seen = {es[0][0]}
            for i in range(k):
                seen.update(v for e in es if seen.intersection(e) for v in e)
            if seen == vertices:
                yield sum(1 << v for v in vertices)


def brute(n):
    pieces = tuple(edge_sets(n))

    @lru_cache(None)
    def rec(allowed):
        if not allowed:
            return (1,)
        v = allowed & -allowed
        out = list(rec(allowed ^ v))
        for p in pieces:
            if p & v and p & allowed == p:
                for i, a in enumerate(rec(allowed ^ p), 1):
                    if i == len(out):
                        out.append(0)
                    out[i] += a
        return tuple(out)

    return rec((1 << (2 * n)) - 1)


def transfer():
    pieces = [i for i in edge_sets(4) if i & 3]
    assert len(pieces) == 23
    batches = [(0, 0)] + [(p, 1) for p in pieces]
    batches += [
        (a | b, 2)
        for a in pieces
        for b in pieces
        if a & 3 == 1 and b & 3 == 2 and not a & b
    ]
    assert len(batches) == 35
    pending = [0]
    rows = dict()
    while pending:
        f = pending.pop()
        if f in rows:
            continue
        rows[f] = Counter(((f | p) >> 2, w) for p, w in batches if not f & p)
        pending.extend(i for i, w in rows[f])
    representatives = (0, 1, 3, 5, 7, 13, 21, 23, 31, 63)

    def index(f):
        swap = ((f & 21) << 1) | ((f & 42) >> 1)
        c = min(f, swap)
        return representatives.index(13 if c == 15 else c)

    mapped = {}
    for f, r in rows.items():
        v = Counter()
        for (g, w), a in r.items():
            v[index(g), w] += a
        i = index(f)
        assert i not in mapped or mapped[i] == v
        mapped[i] = v
    return [mapped[i] for i in range(10)]


class P(tuple):
    def __new__(cls, a=()):
        if isinstance(a, int):
            a = (a,)
        a = list(a)
        while a and not a[-1]:
            a.pop()
        return super().__new__(cls, a)

    def __add__(a, b):
        b = P(b)
        return P(
            (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))
        )

    __radd__ = __add__

    def __neg__(a):
        return P(-i for i in a)

    def __sub__(a, b):
        return a + -P(b)

    def __rsub__(a, b):
        return P(b) + -a

    def __mul__(a, b):
        b = P(b)
        if not a or not b:
            return P()
        c = [0] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                c[i + j] += u * v
        return P(c)

    __rmul__ = __mul__

    def __pow__(a, n):
        c = P(1)
        for i in range(n):
            c = c * a
        return c

    def __floordiv__(a, n):
        assert not a % n
        return P(i // n for i in a)

    def __mod__(a, n):
        return P(i % n for i in a)

    def degree(a):
        return len(a) - 1


t = P([0, 1])
T = transfer()
v = [P(1)] + [P()] * 9
history = [v]
for n in range(1, 55):
    v = [sum((a * t**w * v[j] for (j, w), a in row.items()), P()) for row in T]
    if n <= 8:
        assert v[0] == brute(n)
    history.append(v)
x = t
c = [
    1 + 2 * t,
    13 * t,
    t * (7 + 4 * t - t * t),
    t * (1 - t - 4 * t * t),
    -t * t * (2 + 11 * t + t * t),
    -(t**3) * (9 + 2 * t),
    -(t**3) * (2 - 4 * t + t * t),
    2 * t**4,
    P(),
    t**5,
]
num = [P([1]), -t, -4 * t, -t - t * t, P(), t**3, t**3]
for n, row in enumerate(history):
    assert row[0] == sum(
        (a * history[n - j][0] for j, a in enumerate(c, 1) if j <= n),
        num[n] if n < len(num) else P(),
    )
# Check row-functional rather than merely scalar recurrence on generated rows.
for k in range(10):
    v = [P(int(k == i)) for i in range(10)]
    values = [v[0]]
    for n in range(10):
        v = [sum((a * t**w * v[j] for (j, w), a in row.items()), P()) for row in T]
        values.append(v[0])
    assert values[-1] == sum((a * b for a, b in zip(c, values[-2::-1])), P())
print(
    "Original-board enumeration through width eight, reachable-state aggregation, numerator and exact ten-lag row identity passed."
)
certificate = Path(__file__).with_name("certificate.py").read_text().split("\n", 1)[1]
exec(certificate)
assert all(d.degree() == 2 * n for n, d in enumerate(D[:52], 1))
