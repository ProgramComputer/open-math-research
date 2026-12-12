"""Integer polynomial rows and exact Bernstein certificates. Python standard library."""
from fractions import Fraction
from math import comb


def add(*terms):
    return [sum(p[j] for p in terms if j < len(p)) for j in range(max(map(len, terms)))]


def product(a, b):
    p = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            p[i + j] += u * v
    return p


def minus(a):
    return [-v for v in a]


def values(p, x):
    return sum(v * x**i for i, v in enumerate(p))


def matching_row(n):
    # Independent graph enumeration. Branch on the first available vertex.
    from functools import lru_cache
    neighbors = [[] for _ in range(2*n)]
    for v in range(2*n):
        neighbors[v].append(v ^ 1)
        neighbors[v].extend(w for w in (v-2, v+2) if 0 <= w < 2*n)

    @lru_cache(None)
    def count(mask):
        if not mask:
            return (1,)
        v = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << v)
        with_v = [[0, *count(rest ^ (1 << w))] for w in neighbors[v] if rest & (1 << w)]
        return tuple(add(count(rest), *with_v))

    return list(count((1 << (2*n)) - 1))


def main():
    q = [[1], [-1, 1], [2, -4, 1]]
    for _ in range(14):
        q.append(add(product([-2, 1], q[-1]), product([0, -1], q[-2]), q[-3]))
    for n, p in enumerate(q):
        assert matching_row(n) == [(-1)**k * p[n-k] for k in range(n + 1)]
    deltas = []
    for j in range(1, len(q)-1):
        d = add(product(q[j], q[j]), minus(product(q[j-1], q[j+1])))
        while d and d[-1] == 0:
            d.pop()
        if j >= 4:
            expected = add(product([0, 1], deltas[-1]), product([2, -1], deltas[-2]), deltas[-3])
            assert d == expected[:len(d)] and not any(expected[len(d):])
        deltas.append(d)
    bounds = list(map(Fraction, ("3/2", 4, 4, 8, 8, 20, 20, 20)))
    for j, (b, d) in enumerate(zip(bounds, deltas), 1):
        a = 1 / b
        # Coefficients of (1+z)^j D_j((a+z)/(1+z)), divided by binomial(j,k).
        c = [sum(d[i]*comb(i, h)*a**(i-h)*comb(j-i, k-h)
                 for i in range(j+1) for h in range(i+1) if 0 <= k-h <= j-i)
             / comb(j, k) for k in range(j+1)]
        assert min(c) > Fraction(1, 1000)
        assert (-1)**j * values(q[j], a) > 0
        print(f"D_{j}: left endpoint {a}, least Bernstein coefficient {min(c)}")
    print(f"All {len(q)} rows from the literal matching enumeration agree.")


if __name__ == "__main__":
    main()
