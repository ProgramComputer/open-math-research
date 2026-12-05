from flint import fmpz_poly as P

x = P([0, 1])
t = -x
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
L = []
for n in range(55):
    L.append(sum((a * b for a, b in zip(c, L[::-1])), num[n] if n < len(num) else P()))
D = [L[n] ** 2 - L[n - 1] * L[n + 1] for n in range(1, len(L) - 1)]


def newton(c, m):
    a = [len(c)]
    for i in range(1, m + 1):
        a.append(
            sum((j * k for j, k in zip(c, a[:0:-1])), P())
            + (i * c[i - 1] if i <= len(c) else 0)
        )
    return a


def ext(stride):
    a = newton(c, 90 * stride)
    b = [(a[i] ** 2 - a[2 * i]) // 2 for i in range(0, 45 * stride + 1, stride)]
    q = [P([-1])]
    for i in range(1, 46):
        v = -sum((j * k for j, k in zip(q, b[i:0:-1])), P())
        assert not v % i
        q.append(v // i)
    return q[1:]


# Newton sums give the characteristic polynomial of the exterior square.
# The subsequent vector identity also checks the recurrence directly.
from itertools import combinations

pairs = list(combinations(range(10), 2))


def advance(v):
    out = [P() for _ in pairs]
    for w, (i, j) in zip(v, pairs):
        if j < 9:
            out[pairs.index((i + 1, j + 1))] += w
        else:
            for k, h in enumerate(reversed(c)):
                if k != i + 1:
                    out[pairs.index(tuple(sorted((i + 1, k))))] += (
                        w * h * (1 if k > i + 1 else -1)
                    )
    return out


def subtract(v, coeff, u):
    return [a - coeff * b for a, b in zip(v, u)]


a = ext(1)
r, s = 10 * x, x + x**4
b = [a[0] - r]
b.append(a[1] - s + r * b[0])
for h in a[2:]:
    b.append(h + r * b[-1] + s * b[-2])
assert len(b) == 45
for i, p in enumerate(b, 1):
    residual = p - x**6 * (x - 1) ** 2 if i == 4 else p
    assert residual and min(residual) >= 0
v0 = [P([1])] + [P() for _ in pairs[1:]]
v1 = subtract(advance(v0), r, v0)
v2 = subtract(advance(v1), s, v0)
v = v2
for h in b[:43]:
    v = subtract(advance(v), h, v2)
assert v == [b[43] * u + b[44] * w for u, w in zip(v1, v0)]


def bound(n):
    return [2, 9, 30, 30, 65, 65][n] if n < 6 else 140


from math import comb

for n, p in enumerate(D[:52], 1):
    # x=B*u/(1+u), followed by multiplication by (1+u)^degree.
    m = p.degree()
    q = [
        sum(p[k] * bound(n) ** k * comb(m - k, j - k) for k in range(j + 1))
        for j in range(m + 1)
    ]
    assert min(q) >= 0 and q[-1] > 0
for n in range(10, 54):
    p = D[n - 1] - r * D[n - 2] - s * D[n - 3]
    assert p and min(p) >= 0
print("45 positive multipliers, exact terminal identity, D1..D52 and E10..E53 passed.")
