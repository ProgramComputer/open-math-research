"""Small exact checks of slotted scheduling. No theorem-based pruning."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb

def run(m, k, p, N, count):
    @lru_cache(None)
    def law(tests):
        return [(longs, comb(tests, longs) * p ** (tests-longs) * (1-p) ** longs)
                for longs in range(tests+1)]

    def choices(c, busy):
        if not c:
            if busy == 0:
                yield ()
            return
        for s in range(min(c[0], busy)+1):
            for t in choices(c[1:], busy-s):
                yield (s,) + t

    @lru_cache(None)
    def value(c):
        # Coordinate i counts unfinished jobs that have already run i slots.
        if not sum(c):
            return F(0), {}
        actions = {}
        for a in choices(c, min(m, sum(c))):
            post = [c[i] - a[i] + (a[i-1] if i > 1 else 0) for i in range(k+1)]
            q = F(1)
            for longs, prob in law(a[0]):
                post[1] = c[1] - a[1] + longs
                q += prob * value(tuple(post))[0]
            actions[a] = q
        return min(actions.values()), actions

    def add(c, tail):
        if tail == 0:
            return c
        d = list(c)
        d[k+1-tail] += 1
        return tuple(d)

    for size in range(1, N+1):
        for ages in combinations_with_replacement(range(k+1), size):
            count["states"] += 1
            c = tuple(ages.count(i) for i in range(k+1))
            v, actions = value(c)
            count['actions'] += len(actions)
            n = c[0]
            work = sum(c[i]*(k+1-i) for i in range(1,k+1))
            largest = max((k+1-i for i in ages if i), default=0)
            if n > largest*(m-1):
                lat = (min(m,n),) + (0,)*k
                assert actions[lat] == v
                count['turnpike'] += 1
            if largest <= 1 and n < m:
                # Every already started job consists of a single known slot.
                lat = (n,) + (0,)*(k-1) + (min(c[k], m-n),)
                assert actions[lat] == v
                count['unit_tails'] += 1
            if work >= m*k:
                lower = sum(prob*((n+k*longs+work+m-1)//m)
                            for longs, prob in law(n))
                assert lower == v
                count['predictable'] += 1
            for j in range(k):
                # c includes the n fresh jobs but excludes the marked job.
                if n <= j*(m-1):
                    continue
                rhs = value(add(c,j))[0]
                pre = add((n-1,)+c[1:], j+1)
                lhs = p*value(pre)[0] + (1-p)*value(add(pre,k))[0]
                assert lhs <= rhs
                count['comparisons'] += 1
                if lhs < rhs:
                    count['strict'] += 1
    n = k*(m-1)
    if k >= 2 and p == F(999,1000):
        c = (n,1)+(0,)*(k-1)
        v,a = value(c)
        lat = (min(m,n), min(1,max(m-n,0)))+(0,)*(k-1)
        assert a[lat] > v
        count['sharpness'] += 1
    if (m,k,p) == (3,2,F(2,3)):
        c = (4,1,0)
        print("Example m=3 k=2 p=2/3 n=4 one tail of length 2",
              [(a, str(q)) for a,q in value(c)[1].items()])
    value.cache_clear()

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    summary = Counter()
    for m in (2,3,4,5):
        for k in (1,2,3):
            for p in (F(0),F(1,3),F(2,3),F(999,1000),F(1)):
                run(m,k,p,11,summary)
    print(dict(sorted(summary.items())))
