"""Check the parameter intervals in continuous.md.

NumPy only proposes dyadic polynomials. All enclosures, residual bounds and
acceptance tests use Python integers. Run with Python 3.10+ and NumPy.
"""

from functools import cache
from math import comb

import numpy as np

# Read from left to right. Each depth h means an interval of width 2**(-h).
PARTITIONS = {
    4: (1, 2, 3, 3),
    5: (1, 2, 3, 3),
    6: (1, 2, 3, 4, 5, 5),
    7: (1, 2, 3, 4, 4),
    8: (1, 2, 3, 4, 5, 6, 6),
    9: (1, 2, 3, 4, 5, 5),
    10: (1, 2, 3, 4, 5, 6, 7, 7),
    11: (1, 2, 3, 4, 5, 6, 6),
    12: (1, 2, 3, 4, 5, 6, 7, 8, 8),
    13: (1, 2, 3, 4, 5, 6, 6),
    14: (1, 2, 4, 4, 4, 5, 6, 7, 8, 9, 9),
    15: (2, 2, 3, 3, 4, 4, 5, 5, 5, 6, 7, 7),
    16: (1, 3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 8, 9, 10, 10),
}
N = 9
S = 1 << 80


def require(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


class Model:
    """Polynomial sum(a[i] * h**i) / S, with additive error at most r/S."""

    __slots__ = "a", "r", "size"

    def __init__(self, a, r=0):
        require(len(a) == N + 1 and type(r) is int and r >= 0)
        require(all(type(x) is int for x in a))
        self.a = a
        self.r = r
        self.size = sum(map(abs, a))

    def __neg__(self):
        return Model([-x for x in self.a], self.r)

    def __add__(self, b):
        if not isinstance(b, Model):
            return Model([self.a[0] + b * S] + self.a[1:], self.r)
        return Model([u + v for u, v in zip(self.a, b.a)], self.r + b.r)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if not isinstance(b, Model):
            return Model([b * x for x in self.a], abs(b) * self.r)
        c = convolve(self.a, b.a)
        err = (self.size + self.r) * b.r + self.r * b.size + sum(map(abs, c[N + 1 :]))
        # One unit per rounded coefficient and one for rounding the radius.
        return Model([x // S for x in c[: N + 1]], N + 2 + err // S)

    __rmul__ = __mul__

    def __truediv__(self, b):
        if isinstance(b, Model):
            return self * b.recip()
        require(type(b) is int and b > 0)
        return Model([x // b for x in self.a], N + 2 + self.r // b)

    def __rtruediv__(self, b):
        return b * self.recip()

    def lower(self):
        return 2 * self.a[0] - self.size - self.r

    def recip(self):
        # All denominators must be strictly positive. Check the residual
        # of a proposed inverse series using the multiplication rule above.
        a = self.a
        slack = self.lower()
        require(slack > 0)
        b = [S * S // a[0]]
        for i in range(1, N + 1):
            b.append(-sum(a[j] * b[i - j] for j in range(1, i + 1)) // a[0])
        error = 1 - self * Model(b)
        return Model(b, 1 + (error.size + error.r) * S // slack)


def convolve(a, b):
    c = [0] * (2 * N + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def C(n, d=1):
    require(d > 0)
    return Model([S * n // d] + [0] * N, int((S * n) % d != 0))


def guess(x):
    return Model([int(v * S) for v in x])


def c(j):
    return (j + 1) * (j + 2) // 2


def tail(n, t, z):
    return sum(
        t
        * z
        * (4 * j + 1)
        * c(n - 2 * j)
        / (z - t * c(2 * j))
        / (z - t * c(2 * j - 2))
        / (z - c(n - 2 * j))
        for j in range(1, n // 2 + 1)
    )


def sec_guess(n, t):
    """Floating proposal for the secular root, used only for interpolation."""
    M = c(n)
    l, r = M, 2 * M
    for _ in range(52):
        w = (l + r) / 2
        if (w - M) * (1 - tail(n, t, w)) < t * M / (w - t):
            l = w
        else:
            r = w
    return r


def secular(n, t):
    """Certify z via the decreasing fixed-point equation."""
    M = c(n)
    pts = np.cos(np.pi * np.arange(N + 1) / N)
    V = np.vander(pts, N + 1, increasing=True)
    vals = [sec_guess(n, x) for x in V @ np.array([v / S for v in t.a])]
    p = guess(np.linalg.inv(V) @ np.array(vals))
    err = M + t * M / (p - t) / (1 - tail(n, t, p)) - p
    return Model(p.a, err.size + err.r)


def compare_blocks(n, a, b):
    """Odd n. Cancel the factor a-b before enclosing the endpoint test."""
    M = c(n)
    H = 0
    for i in range(n // 2 + 1):
        J, D, E = c(n - 2 * i), c(2 * i), c(2 * i - 2)
        r = (4 * i + 1) * J * (J - D - E + (a + b - a * b * J) * D * E)
        for h in (a, b):
            if i > 0:
                r = r * (1 - h * M) / (1 - h * J)
            r = r / (1 - h * D) / (1 - h * E)
        H += r
    require(H.lower() > 0)


# Spatial polynomials in the Chebyshev basis. An odd univariate index j
# includes a factor x so that x P_j(x) is polynomial in 2*x**2-1.
@cache
def P(j):
    raw = {
        r: (1 + (r > 0))
        * C(comb(j - r, (j - r) // 2) * comb(j + r, (j + r) // 2), 4**j)
        for r in range(j % 2, j + 1, 2)
    }
    if j % 2 == 0:
        return {r // 2: v for r, v in raw.items()}
    p = {}
    for r, v in raw.items():
        for k in (r // 2, r // 2 + 1):
            p[k] = p.get(k, 0) + v / 2
    return p


def add(a, b, h=1):
    d = a.copy()
    for k, v in b.items():
        d[k] = d.get(k, 0) + h * v
    return d


@cache
def D(j):
    d = {}
    for i in range(j % 2, j + 1, 2):
        d = add(d, P(i), 2 * i + 1)
    return d


def mul(a, b):
    return {(i, j): v * w for i, v in a.items() for j, w in b.items()}


def F(j, h):
    return add({i: u * (1 - h * c(j)) for i, u in P(j).items()}, D(j), h)


def K(j, h):
    inv = 1 / (1 - h * c(j))
    return {i: inv * u for i, u in D(j).items()}


def kernels(n, t):
    z = secular(n, t)
    a, b = 1 / z, t / z
    d = n // 2
    if n % 2:
        compare_blocks(n, a, b)
    f = {}
    p = K(0, b)
    for j in range(1, d + 1):
        q = K(2 * j, b)
        f = add(f, mul(K(n - 2 * j, a), add(q, p, -1)), a * b)
        p = q
    f = add(f, mul(D(n), {0: 1}), (1 - sum(f.values())) / c(n))
    if n % 2 == 0:
        g = add(mul({0: 1}, F(n + 1, b)), mul(F(n, a), {0: C(1, 2), 1: C(1, 2)}), -1)
    else:
        g = {}
        p = {}
        for j in range(0, d + 1):
            q = K(2 * j + 1, b)
            g = add(g, mul(K(n - 2 * j - 1, a), add(q, p, -1)), a * b)
            p = q
        g = add(g, mul({0: 1}, F(n + 1, b)), 1 - sum(g.values()))
    return f, g, add(bez(f, g, a, b), bez(g, f, a, b), -1)


@cache
def M(i):
    return C(1) if i == 0 else C(-1, 4 * i * i - 1)


@cache
def div(i):
    return [
        (p, q, (1 + (p > 0)) * (1 + (q > 0)))
        for q in range(i)
        for p in range(i - q - 1, -1, -2)
    ]


def bez(f, g, a, b):
    """The first product of divided differences, integrated against L.

    The two outer passes implement (I-aE) times I and (-bI) times E.
    U[q,j] is the first factor integrated in the first variable. For
    each j, integrate the second factor times T_j in the second variable.
    """
    H = {}
    for E in (0, 1):
        U = {}
        for (i, j), fij in f.items():
            for p, q, w in div(i):
                mu = M(p) - a if E == 0 else -b * M(p)
                U[q, j] = U.get((q, j), 0) + w * mu * fij
        for j in set(j for q, j in U):
            V = {}
            for (k, l), gkl in g.items():
                for m, r, w in div(l):
                    mu = (M(j + m) + M(abs(j - m))) / 2 if E == 0 else 1
                    V[k, r] = V.get((k, r), 0) + w * mu * gkl
            for (q, h), u in U.items():
                if h == j:
                    for (k, r), v in V.items():
                        x = (u * v) / 2
                        for d in (q + k, abs(q - k)):
                            H[d, r] = H.get((d, r), 0) + x
    return H


@cache
def ix(d):
    return [(i, k - i) for k in range(d + 1) for i in range(k + 1)]


def product_rows(i, j, k, l):
    # Four times T_i(U) T_j(V) T_k(U) T_l(V). Repetitions count.
    return (
        (i + k, j + l),
        (i + k, abs(j - l)),
        (abs(i - k), j + l),
        (abs(i - k), abs(j - l)),
    )


def propose(polys, degrees, edge):
    """Generate multiplier polynomials by a floating linear solve."""
    basis = (lambda d: [(0, j) for j in range(d + 1)]) if edge else ix
    D = sum(degrees) - 1 if edge else 2 * (degrees[0] + degrees[1]) - 4
    row = {k: i for i, k in enumerate(basis(D))}
    cols = [basis(D - d) for d in degrees]
    R, L = len(row), sum(map(len, cols))
    A = np.zeros((N + 1, R, L))
    start = 0
    for poly, indices in zip(polys, cols):
        for (i, j), v in poly.items():
            w = np.array([a / (4 * S) for a in v.a])
            for col, (k, l) in enumerate(indices, start):
                for key in product_rows(i, j, k, l):
                    A[:, row[key], col] += w
        start += len(indices)
    x = np.zeros((N + 1, L))
    y = np.zeros((N + 1, R))
    y[0, 0] = 1
    B = np.linalg.pinv(A[0])
    for j in range(N + 1):
        x[j] = B @ y[j]
        y[j + 1 :] -= A[1 : N + 1 - j] @ x[j]
    coeff = iter(x.T)
    return [{key: guess(next(coeff)) for key in indices} for indices in cols]


def check_identity(polys, multipliers):
    """Exact bound for 4*S*S times the uniform error in a unit identity."""
    require(len(polys) == len(multipliers))
    residual = {(0, 0): [-4 * S * S] + [0] * (2 * N)}
    error = 0
    for poly, mult in zip(polys, multipliers):
        for (i, j), v in poly.items():
            for (k, l), m in mult.items():
                require(m.r == 0)
                error += 4 * v.r * m.size
                terms = convolve(v.a, m.a)
                for key in product_rows(i, j, k, l):
                    if key not in residual:
                        residual[key] = [0] * (2 * N + 1)
                    row = residual[key]
                    for r, value in enumerate(terms):
                        row[r] += value
    error += sum(sum(map(abs, row)) for row in residual.values())
    require(20 * error < 19 * 4 * S * S)


def restrict(poly, side):
    """Store a univariate edge restriction in the second coordinate."""
    result = {}
    for (i, j), v in poly.items():
        if side == "V=1":
            k, w = i, v
        elif side == "U=1":
            k, w = j, v
        else:
            require(side == "U=-1")
            k, w = j, (-1) ** i * v
        result[0, k] = result.get((0, k), 0) + w
    return result


def check(n, left, right):
    require(0 <= left < right <= S and (left + right) % 2 == 0)
    t = Model([(left + right) // 2, (right - left) // 2] + [0] * (N - 1))
    polys = kernels(n, t)
    r, s = (n + 1) // 2, n // 2 + 1
    check_identity(polys, propose(polys, (r, s, n - 1), False))
    edges = [("U=1", (n // 2, s)), ("V=1", (r, n // 2))]
    if n % 2 == 0:
        edges.append(("U=-1", (n // 2, s)))
    for side, degrees in edges:
        pair = [restrict(poly, side) for poly in polys[:2]]
        check_identity(pair, propose(pair, degrees, True))


if __name__ == "__main__":
    total = 0
    for n in range(4, 17):
        left = 0
        for depth in PARTITIONS[n]:
            right = left + (S >> depth)
            check(n, left, right)
            left = right
        require(left == S)
        total += len(PARTITIONS[n])
        print(f"PASS n={n}, {len(PARTITIONS[n])} intervals", flush=True)
    print(f"PASS {total} intervals, every identity error below 19/20.")
