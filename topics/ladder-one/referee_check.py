from fractions import Fraction as F
from math import comb


def edge_matchings(n):
    edges = tuple([(2*c, 2*c+1) for c in range(n)] +
                  [(2*c+r, 2*c+r+2) for c in range(n-1) for r in range(2)])
    counts = [0] * (n+1)

    def enumerate_sets(start, occupied, k):
        counts[k] += 1
        for i in range(start, len(edges)):
            u, v = edges[i]
            bits = (1 << u) | (1 << v)
            if not occupied & bits:
                enumerate_sets(i+1, occupied | bits, k+1)

    enumerate_sets(0, 0, 0)
    return counts


# Interpolate from samples at integers using successive forward differences.
def interpolate(samples):
    coeff = [F(0)] * len(samples)
    basis = [F(1)]
    for degree in range(len(samples)):
        for k, b in enumerate(basis):
            coeff[k] += samples[0] * b
        samples = [y-x for x, y in zip(samples, samples[1:])]
        basis = [(b-degree*c)/(degree+1)
                 for b, c in zip([F(0), *basis], [*basis, F(0)])]
    return coeff


rows = [edge_matchings(n) for n in range(10)]


def q(n,x):
    return sum((-1)**k * c * x**(n-k) for k,c in enumerate(rows[n]))


def d(n,x):
    return q(n,x)**2-q(n-1,x)*q(n+1,x)


for n, a in enumerate((F(2,3), F(1,4), F(1,4), F(1,8), F(1,8),
                       F(1,20), F(1,20), F(1,20)), 1):
    samples = [(1+z)**n * d(n, (a+z)/(1+z)) for z in range(n+1)]
    result = min(c/comb(n,k) for k,c in enumerate(interpolate(samples)))
    assert (-1)**n*q(n,a) > 0
    print(n, result)
