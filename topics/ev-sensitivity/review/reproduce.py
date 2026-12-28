"""Independent reconstruction from Aveklouris, Vlasiou and Zwart (2.3)-(2.4).

Run python3 reproduce.py. All calculations are over Q or Q[t]. The checks
are coefficient identities and uniform bounds, with no sampling or optimizer.
"""
from fractions import Fraction as Q
from itertools import permutations
from math import prod

if not __debug__:
    raise SystemExit("Run with assertions enabled (omit -O).")


class Poly(tuple):
    """Rational coefficients in increasing degree, omitting trailing zeros."""

    def __new__(cls, value):
        if isinstance(value, (int, Q)):
            value = [value]
        coeffs = list(map(Q, value))
        while coeffs and not coeffs[-1]:
            coeffs.pop()
        return super().__new__(cls, coeffs)

    def coeff(self, i):
        return self[i] if i < len(self) else Q(0)

    def __add__(self, other):
        other = Poly(other)
        return Poly(self.coeff(i) + other.coeff(i)
                    for i in range(max(len(self), len(other))))

    __radd__ = __add__

    def __neg__(self):
        return Poly(-x for x in self)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = Poly(other)
        out = [Q(0)] * (len(self) + len(other))
        for i, a in enumerate(self):
            for j, b in enumerate(other):
                out[i + j] += a * b
        return Poly(out)

    __rmul__ = __mul__

    def bound(self, start):
        """Upper bound on the absolute tail divided by t^start, |t| <= 1/100."""
        return sum(abs(x) * Q(1, 100)**i for i, x in enumerate(self[start:]))

    def positive(self):
        assert self.coeff(0) > Q(1, 100)*self.bound(1), self


T = Poly([0, 1])
nodes = (1, 2, 3, 4)
parent = {1: 0, 2: 1, 3: 2, 4: 2}
r = {k: Q(1) for k in nodes}
x = {1: Q(1, 2), 2: Q(1), 3: Q(1), 4: Q(1)}
low = {1: 14, 2: 10, 3: 8, 4: 8}
for k in (2, 3, 4):
    j = parent[k]
    assert r[j] / x[j] >= r[k] / x[k]


def recover(diag, cross):
    """Bottom-up subtree balances, with incoming edges indexed by child.

    P and Q at k include all losses strictly inside k's subtree. Losses
    on the incoming edge of k first enter its parent's subtree balance.
    """
    power, active, reactive = {}, {}, {}
    for k in reversed(nodes):
        children = [j for j in nodes if parent[j] == k]
        below_p = sum(active[j] for j in children)
        below_q = sum(reactive[j] for j in children)
        for j in children:
            loss = (diag[k] - 2*cross[j] + diag[j]) * (1 / (r[j]**2 + x[j]**2))
            below_p += r[j] * loss
            below_q += x[j] * loss
        power[k] = (cross[k] - diag[k] - x[k]*below_q) * (1/r[k]) - below_p
        active[k] = power[k] + below_p
        reactive[k] = below_q
    return [power[k] for k in nodes]


def column(v, k, cross_only=False):
    """One column of d(power)/dV or d(power)/dW_parent(k),k."""
    diag = [2*v[i] if i == k and not cross_only else 0 for i in range(5)]
    cross = {}
    for j in nodes:
        i = parent[j]
        if cross_only:
            cross[j] = int(j == k)
        else:
            cross[j] = (v[i] if j == k else 0) + (v[j] if i == k else 0)
    return recover(diag, cross)


def rank_one(v):
    assert v[0] == 18
    return recover([a*a for a in v], {k: v[parent[k]]*v[k] for k in nodes})


def dot(a, b):
    return sum(u*w for u, w in zip(a, b))


def family(f, scale):
    s = scale*T
    v = [18, 14, 10, 9+4*s, 9-4*s]
    for k in nodes:
        if k <= 2:
            assert v[k] == low[k]
        else:
            (v[k]-low[k]).positive()
        Poly(18-v[k]).positive()
    power = list(map(Poly, rank_one(v)))
    assert power == [Q(9, 2)+8*s*s, Poly(20), 9-32*s-16*s*s, 9+32*s-16*s*s]
    q = [Q(6, 5)*(1-y)*(1+f*y) for y in (s, -s)]
    pop = power[:2] + [a*b*b for a, b in zip(power[2:], q)]
    for a, b in zip(power, pop):
        a.positive()
        (100-b).positive()
    for b in q:
        (b-1).positive()

    # Recover the two free support prices by Cramer's rule on leaf voltages.
    J = [column(v, k) for k in nodes]
    (a, b), (c, d) = [row[:2] for row in J[2:]]
    u, w = [-dot(row[2:], q) for row in J[2:]]
    det = a*d-b*c
    assert det == 40*s
    nums = [u*d-b*w, a*w-u*c]
    assert all(n.coeff(0) == 0 for n in nums)
    prices = [Poly(n[1:])*(1 / det.coeff(1)) for n in nums]
    assert prices == [Q(24, 5)*f*(1-s*s), (24+6*f)/25*(1-s*s)]
    for price in prices:
        price.positive()
        (1-price).positive()
    weights = prices + q

    # d(weighted power)/dV_i equals 2 V_i times the diagonal residual.
    h = [dot(weights, row) for row in J]
    assert not h[2] and not h[3]
    for value in h[:2]:
        (-value).positive()
    for k in nodes:
        dot(weights, column(v, k, cross_only=True)).positive()
    print(f"f={f}, scale={scale}, prices at 0={prices[0][0]}, {prices[1][0]}, "
          f"voltage derivatives at 0={h[0][0]}, {h[1][0]}")
    return pop, power


def compare():
    z, a = family(Q(9, 100), Q(1))
    y, b = family(Q(17, 200), Q(4838, 4847))
    assert [p.coeff(0) for p in z] == [Q(9, 2), 20, Q(324, 25), Q(324, 25)]
    dz = [u-v for u, v in zip(z, y)]
    assert all(d.coeff(0) == d.coeff(1) == 0 for d in dz)
    assert dz[0].coeff(2) > 0
    assert all(d.bound(2) < 1 for d in dz)
    gap = b[2]-a[2]
    assert gap.coeff(0) == 0 and gap.coeff(1) == Q(288, 4847)
    assert gap.coeff(2) > 0 and len(gap) == 3
    print("For 0 < t <= 1/100, input gap < t^2 and output gap > 288t/4847.")


def determinant(rows):
    return sum((-1)**sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4))
               * prod(rows[i][p[i]] for i in range(4))
               for p in permutations(range(4)))


def check_lemma_hypothesis():
    v = [18, 15, 13, Q(25, 2), Q(25, 2)]
    assert all(low[k] < v[k] < 18 for k in nodes)
    assert rank_one(v) == [Q(129, 8), 13, Q(25, 4), Q(25, 4)]
    jac = [column(v, k) for k in nodes]
    assert determinant(jac) == 17847
    print("Auxiliary all-capped input gives rank-one voltage Jacobian det = 17847.")


if __name__ == "__main__":
    compare()
    check_lemma_hypothesis()
    print("All exact checks passed.")
