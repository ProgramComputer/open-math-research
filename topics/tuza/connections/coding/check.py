"""Finite checks for the matching insertion argument. Requires Python 3.10+."""
from itertools import combinations as choose
from functools import lru_cache


def edges(v):
    return frozenset(map(frozenset, choose(v, 2)))


def triangles(v, E):
    return tuple(t for a in choose(v, 3) if (t := edges(a)) <= E)


@lru_cache(None)
def opt(T):
    if not T:
        return 0, 0
    t = T[0]
    rest = T[1:]
    nu = max(opt(rest)[0], 1 + opt(tuple(a for a in rest if not (a & t)))[0])
    tau = 1 + min(opt(tuple(a for a in rest if e not in a))[1] for e in t)
    return nu, tau


def local(n):
    V = set(range(n))
    K = edges(V)
    cuts = {edges(A) | edges(V - set(A)) for A in choose(V, n // 2)}
    T = triangles(V, K)
    count = exceptional = 0
    for m in range(n + 1):
        for z in choose(K, m):
            S = set(z)
            count += 1
            if n == 3:
                assert len(S) <= 2 or S == K
            elif n == 4:
                if any(any(not (t & (S - c)) for t in T) for c in cuts):
                    continue
                exceptional += 1
                assert m == 4 and K - S in cuts
                pairs = [c for c in cuts if c <= S]
                assert len(pairs) == 2
                for a in pairs[0]:
                    for b in pairs[1]:
                        assert any(not (t & {a, b}) for t in T)
            else:
                A = min((S - c for c in cuts), key=len)
                assert len(A) <= n - 3
                if n == 5:
                    assert opt(triangles(V, K - A))[0] >= 2
                else:
                    assert opt(triangles(V, K - set(list(A)[:1])))[0] >= 4
    print('K', n, 'supports', count, 'exceptional squares', exceptional)


def global_test():
    # Fix a matching of size k up to relabelling. Test every eligible old graph.
    V = range(6)
    K = edges(V)
    for k in range(4):
        M = {frozenset((2*i, 2*i+1)) for i in range(k)}
        E = list(K - M)
        count = 0
        Q = [edges(q) for q in choose(V, 4)]
        for j in range(len(E)+1):
            for D in choose(E, j):
                H = set(D)
                if any(len(q & H) == 5 for q in Q):
                    continue
                T = triangles(V, H | M)
                nu, tau = opt(T)
                assert tau <= 2 * nu
                assert all(len(t & M) <= 1 for t in T)
                count += 1
        print('n = 6, matching size', k, 'old graphs', count)


for n in range(3, 7):
    local(n)
for n in range(7, 10001):
    leave = [n//2, 0, n//2, 0, n//2 + 1, 4][n % 6]
    p = (n*(n-1)//2 - leave)//3
    assert 2*p >= n*(n-1)//2 - n*n//4 + (n+1)//2
global_test()
# Failure of fixed K4 cover + avoidance. Each active edge supports a page.
K = edges(range(4))
H = K | {frozenset((i+4, (i+1)%4)) for i in range(4)}
M = {frozenset((i+4, i)) for i in range(4)}
S = set().union(*(t & K for t in triangles(range(8), H | M) if t & M))
T = triangles(range(4), K)
assert len(S) == 4 and all(t & (S - set(c)) for c in choose(K, 2)
                           if all(u & set(c) for u in T) for t in T)
print('fixed-cover obstruction (nu,tau)',opt(triangles(range(8), H | M)))


def nonmatching_test():
    from itertools import product
    V = set(range(5))
    K = list(edges(V))
    Q = [edges(q) for q in choose(V, 4)]
    cliques = [edges(q) for n in range(2,6) for q in choose(V,n)]
    count = 0
    for colors in product(range(3), repeat=len(K)):
        M = {e for e,c in zip(K,colors) if c == 2}
        if len(set().union(*M)) == 2*len(M):
            continue
        H = {e for e,c in zip(K,colors) if c == 1}
        if any(len(q & H) == 5 for q in Q):
            continue
        T = triangles(V, H | M)
        if any(len(t & M) > 1 for t in T):
            continue
        use = {e:sum(e in t and bool(t & M) for t in T) for e in H}
        if max(use.values(),default=0) > 2:
            continue
        allcl = [c for c in cliques if c <= H]
        blocks = [c for c in allcl if not any(c < d for d in allcl)]
        if any(sum(use[e] for e in b)>len(set().union(*b)) for b in blocks):
            continue
        nu,tau = opt(T)
        assert tau <= 2*nu
        count += 1
    print('n = 5, eligible nonmatching pairs', count)


nonmatching_test()
