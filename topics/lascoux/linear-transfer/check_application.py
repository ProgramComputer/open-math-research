"""Exact checks for the written commuting-defect application. Python 3.10+."""
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb, gcd, prod
import json


def subsets(seq):
    for r in range(len(seq) + 1):
        yield from combinations(seq, r)


def perm(n, marks):
    p = list(range(n, 0, -1))
    for j in marks:
        p[j-1], p[j] = p[j], p[j-1]
    return tuple(p)


def applied_generators(p):
    # Sort by swapping adjacent positions. These right multiplications
    # undo the reduced word in the order the operators act on the input.
    p = list(p)
    indices = []
    for j in range(1, len(p)):
        while j and p[j-1] > p[j]:
            j -= 1
            p[j], p[j+1] = p[j+1], p[j]
            indices.append(j)
    assert p == list(range(1, len(p)+1))
    return indices


def direct(n, k, word):
    # In the coordinates y=x-1, each isobaric step lowers total degree
    # by at most one. For a constant term we may discard higher terms.
    cap = len(word)
    coef = {(): 1}
    for i in range(n):
        degree = (n-1-i)*k
        coef = {a+(j,): val*comb(degree, j) for a, val in coef.items()
                for j in range(min(cap-sum(a), degree)+1)}
    for i in word:
        cap -= 1
        out = defaultdict(int)
        for ex, val in coef.items():
            x, y = ex[i:i+2]
            for extra in (0, 1):
                a, b = x+extra, y
                if sum(ex)+extra-1 > cap:
                    continue
                for u in range(min(a,b), max(a,b)):
                    v = a+b-1-u
                    out[ex[:i]+(u,v)+ex[i+2:]] += val if a > b else -val
        coef = out
    return coef.get((0,)*n, 0)


@cache
def value(n, k, lowered):
    gaps = [k+1-(j in lowered) for j in range(1,n)]
    intervals = [(i,j) for i in range(n) for j in range(i+1,n)]
    a = prod(sum(gaps[i:j]) for i,j in intervals)
    b = prod(j-i for i,j in intervals)
    assert a % b == 0
    return a // b


def numerator(n, marks):
    word = applied_generators(perm(n, marks))
    d = len(word)
    assert d == comb(n, 2) - len(marks)
    vals = []
    for k in range(d+1):
        v = sum((-1)**len(a)*value(n, k, a) for a in subsets(marks))
        if n <= 6:
            assert v == direct(n, k, word), (n, marks, k)
        vals.append(v)
    h = [sum((-1)**j*comb(d+1,j)*vals[r-j] for j in range(r+1)) for r in range(d+1)]
    while h[-1] == 0:
        h.pop()
    assert h[0] == 1 and all(v > 0 for v in h)
    assert len(h) == max(d, 1)
    return h


def interlace(large, small):
    # If P and Q have positive leading terms and deg P = deg Q + 1,
    # a positive multiple of -rem(P,Q) gives the next row. Unit degree
    # drops through a positive constant certify interlacing inductively.
    p, q = large, small
    while True:
        assert len(p) == len(q)+1 and p[-1] > 0 and q[-1] > 0
        if len(q) == 1:
            return
        a, b = p[-1], q[-1]
        r = [b*x-a*y for x,y in zip(p, [0]+q)][:-1]
        r = [r[-1]*y-b*x for x,y in zip(r, q)][:-1]
        assert r[-1] > 0
        g = gcd(*r)
        p, q = q, [x//g for x in r]


def run():
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    rows = []
    for n in range(2, 9):
        hs = {J:numerator(n,J) for J in subsets(range(1,n))
              if all(j+1 not in J for j in J)}
        covers = 0
        for J, wpoly in hs.items():
            for i in J:
                R = tuple(j for j in J if j != i)
                a = n-i
                left = {a:a+1, a+1:a}
                assert tuple(left.get(x,x) for x in perm(n,J)) == perm(n,R)
                if n == 2:
                    assert wpoly == hs[R] == [1]
                else:
                    interlace(hs[R], wpoly)
                covers += 1
        rows.append(dict(n=n, permutations=len(hs), covers=covers,
                         direct_values=sum(comb(n,2)-len(J)+1 for J in hs) if n<=6 else 0))
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    run()
