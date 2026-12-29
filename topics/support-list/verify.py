"""Exact finite witnesses for Csóka's two support lists and infinite-family identities.

Run with Python 3.10+ using python3 verify.py. No external packages needed.
All tuple entries of a polynomial are ordered from constant term up.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, prod


def strict_floor(value, parity=None):
    s = (value.numerator - 1) // value.denominator
    return s if parity is None or s % 2 == parity else s - 1


def candidate_sizes(n, k, threshold):
    t = 2 * threshold - 1
    v3 = {
        strict_floor(1 / threshold), strict_floor(1 / t, 1),
        5, 7, 8, 11, 14, 17, 20, 23, 26,
        strict_floor(k / threshold), strict_floor((2*k - n) / t, n % 2),
        n - 10, n - 7, n - 6, n - 5, n - 4, n - 3, n,
    }
    v2 = v3 | {n - r for r in (9, 12, 13, 15, 18, 21, 24)}
    return sorted(v3 & set(range(1, n+1))), sorted(v2 & set(range(1, n+1)))


def witness(n,k,d):
    v3, v2 = candidate_sizes(n, k, d)
    a, b = d.numerator, d.denominator
    sizes = range(1, n+1)
    counts = {s: sum(comb(s, j) * comb(n-s, k-j)
                     for j in range(k+1) if b*j > a*s) for s in sizes}
    if n == 37:
        assert v3 == [5, 7, 8, 11, 14, 17, 20, 23, 26, 27, 30, 31, 32, 33, 34, 37]
        assert 29 not in v2
        assert counts[29] == 1425060
        assert max(counts[s] for s in sizes if s != 29) == 1418592 == counts[5]
        best = 29
    else:
        assert n == 22
        assert v3 == [5, 6, 7, 8, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22]
        assert 13 not in v3 and 13 in v2
        assert counts[13] == 988
        assert max(counts[s] for s in sizes if s != 13) == 980 == counts[6]
        best = 13
    # Direct enumeration, independent of the hypergeometric formula.
    # The jth hit is present on a prefix of length s iff its one-based
    # position is <= s. It is necessary and sufficient when ceil((a*s+1)/b)=j.
    # Check every size by adding 1 on the winning subinterval of each block.
    delta = [0] * (n+2)
    for sample in combinations(sizes, k):
        for j, pos in enumerate(sample, 1):
            start = max(pos, b*(j-1)//a+1)
            stop = (b*j-1)//a
            if start <= stop:
                delta[start] += 1
                delta[stop+1] -= 1
    running = 0
    for s in sizes:
        running += delta[s]
        assert running == counts[s]
    print('v3 valid sizes', v3)
    print('v2 valid sizes', v2)
    print('All', comb(n,k), 'samples checked for each of', n, 'support sizes.')
    print('Endpoints and winning counts', [(s, counts[s]) for s in sizes
          if (s+1)*a//b > s*a//b and s*a//b < k])
    print('Best support',best, 'wins on',counts[best],
          'samples. Best proceedings count',max(counts[t] for t in v3))


def multiply(*factors):
    result = (1,)
    for factor in factors:
        acc = [0]*(len(result)+len(factor)-1)
        for i, a in enumerate(result):
            for j, b in enumerate(factor):
                acc[i+j] += a*b
        result = tuple(acc)
    return result


def difference(p, q):
    assert len(p) == len(q)
    return tuple(a-b for a, b in zip(p, q))


def falling(c, b, k):
    """The falling factorial of c+b*x to order k."""
    return multiply(*[(c-i, b) for i in range(k)])


def rational_G(h, offset):
    """Numerator and denominator for G_h(x+offset)."""
    r = 6 - h
    terms = []
    for q in range(1, r+1):
        terms.append(multiply((comb(6,h+q),), falling(offset,1,q),
                              *[(5*offset - 3 + i, 5) for i in range(q, r)]))
    num = tuple(map(sum, zip(*terms)))
    den = multiply(*[(5*offset - 3 + i, 5) for i in range(r)])
    return num, den


def identities():
    for h in range(1,6):
        a, b = rational_G(h,1)
        c, d = rational_G(h,2)
        gap = difference(multiply(a,d), multiply(b,c))
        assert gap[-2:] == (0,0) and min(gap[:-2]) > 0
        print('G',h,gap[:-2])
    # m = x+6, n = 6x+37, n-m = 5x+31
    win = multiply(falling(31,5,7), (72,13))
    first = difference(falling(37,6,8),multiply(falling(31,5,5),falling(32,6,3)))
    last = multiply(falling(31,5,3),falling(34,6,5))
    for name, rival in [('first',first), ('last',last)]:
        gap = difference(win, rival)
        assert min(gap) > 0
        print('gap to', name, gap)


if __name__ == '__main__':
    witness(22,3,Fraction(5,33))
    witness(37,6,Fraction(11,64))
    identities()
