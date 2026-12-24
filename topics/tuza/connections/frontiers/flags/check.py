"""Small exact regressions for the Ramsey, density and amplification notes."""
from fractions import Fraction as Q
from itertools import combinations, product
from functools import lru_cache


def lp(weights, triangles):
    """Primal packing simplex, returning both exact optimal certificates."""
    m, h = len(weights), len(triangles)
    B = list(range(h, h + m))
    A = [[Q(i in T) for T in triangles] +
         [Q(i == j) for j in range(m)] + [Q(w)] for i, w in enumerate(weights)]
    A += [[Q(-1)] * h + [Q(0)] * (m + 1)]
    while True:
        col = next((j for j in range(m + h) if A[m][j] < 0), None)
        if col is None:
            break
        row = min((i for i in range(m) if A[i][col] > 0),
                  key=lambda i: (A[i][-1]/A[i][col], B[i]))
        B[row] = col
        A[row] = [x / A[row][col] for x in A[row]]
        for i in range(m + 1):
            if i != row and A[i][col]:
                A[i] = [u - A[i][col]*v for u, v in zip(A[i], A[row])]
    x = A[m][-1]
    f = A[m][h:-1]
    y = [Q(0)] * h
    for i, j in enumerate(B):
        if j < h:
            y[j] = A[i][-1]
    assert min(f) >= 0 and min(y, default=0) >= 0
    assert all(sum(y[j] for j, T in enumerate(triangles) if i in T) <= w
               for i, w in enumerate(weights))
    assert all(sum(f[i] for i in T) >= 1 for T in triangles)
    assert x == sum(y) == sum(fi*w for fi, w in zip(f, weights))
    return x, f


def independence(adj, mask):
    if not mask:
        return 0
    bit = mask & -mask
    return max(independence(adj, mask ^ bit),
               1 + independence(adj, mask & ~adj[bit.bit_length()-1] ^ bit))


@lru_cache(None)
def ramsey(m):
    """Exact a(m) for the small orders that occur here."""
    pairs = tuple(combinations(range(m), 2))
    best = m
    for bits in range(1 << len(pairs)):
        adj = [0] * m
        for j, (a, b) in enumerate(pairs):
            if bits >> j & 1:
                if adj[a] & adj[b]:
                    break
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        else:
            best = min(best, independence(adj, (1 << m)-1))
    return best


def cases(n, max_weight):
    V = range(n)
    E = list(combinations(V, 2))
    m = len(E)
    all_triangles = [tuple(E.index(e) for e in combinations(S, 2))
                     for S in combinations(V, 3)]
    tmasks = [sum(1 << j for j in T) for T in all_triangles]
    cuts = [[i for i, (a, b) in enumerate(E)
             if (bits >> a ^ bits >> b) & 1] for bits in range(1 << (n-1))]
    cover_cache = {}

    @lru_cache(None)
    def pack(w):
        return max((1 + pack(tuple(x - (i in T) for i, x in enumerate(w)))
                    for T in all_triangles if all(w[j] for j in T)), default=0)

    checked = signings = 0
    for w in product(range(max_weight+1), repeat=m):
        mask = sum(1 << i for i, v in enumerate(w) if v)
        tris = [T for T in all_triangles if all(w[i] for i in T)]
        if mask not in cover_cache:
            cover_cache[mask] = [S for S in range(1 << m)
                                 if not S & ~mask and all(S & T for T in tmasks if T & mask == T)]
        t = min(sum(w[i] for i in range(m) if S >> i & 1)
                for S in cover_cache[mask])
        x, f = lp(w, tris)
        D = 2*x - t
        edges = sorted((i for i, v in enumerate(w) for _ in range(v)),
                       key=lambda i: -f[i])
        assert all(2*f[edges[i]] + f[edges[2*t-1-i]] >= 1 for i in range(t))
        B, R = edges[:t], edges[t:]
        assert D >= sum(f[i] for i in R) + sum(max(2*f[i]-1, 0) for i in B)
        b = (t+1)//2
        assert 4*D >= ramsey(b)
        if 8*(x-pack(w)) <= ramsey(b):
            assert t <= 2*pack(w)
        cut = max(cuts, key=lambda C: sum(i in C for i in B))
        candidates = [i for i in B if i in cut][:b]
        assert len(candidates) == b
        breaks = sorted({Q(0), Q(1, 4)} | {z for i in edges
                         for z in (f[i], (1-f[i])/2) if 0 < z < Q(1, 4)})
        for l, r in zip(breaks, breaks[1:]):
            z = (l+r)/2
            L = [i for i in R if f[i] < z]
            p = len(R) - len(L)
            q = [i for i in candidates if f[i] <= 1-2*z]
            adj = [0] * len(q)
            for a, b1 in combinations(range(len(q)), 2):
                if any(tuple(sorted((q[a], q[b1], i))) in tris for i in L):
                    assert not adj[a] & adj[b1]
                    adj[a] |= 1 << b1
                    adj[b1] |= 1 << a
            assert p >= independence(adj, (1 << len(q))-1)
            assert p + b - len(q) >= ramsey(b)
        if max_weight == 1:
            assert 8*n*n*D >= t*t
            S = mask
            while True:
                if all((S & T).bit_count() <= 1 for T in tmasks if T & mask == T):
                    c = (mask ^ S).bit_count()
                    assert 2*n*n*(c-t) >= c*c
                    signings += 1
                if not S:
                    break
                S = mask & (S-1)
        checked += 1
    extra = f" triangle-independent signings={signings}" if max_weight == 1 else ""
    print(f"PASS n={n} max_weight={max_weight} cases={checked}{extra}")


def slopes():
    p, q = 5, 11
    def prod(a,b):
        x,y,z,s = a
        u,v,w,t = b
        return ((x+u)%p, (y+v)%p, (z+w+3*(x*v-y*u))%p, (s+t)%q)
    steps = {}
    for i,j,b in product(range(1,5), range(1,5), range(2)):
        if i == j:
            continue
        a = ((j-i)%p, (j*j-i*i)%p, (j-i)**3%p, (j-i)*b%q)
        assert a not in steps and a[0]
        steps[a] = (i,j,b)
    closed = 0
    for a, b in product(steps, repeat=2):
        i,j,s = steps[a]
        k,l,t = steps[b]
        hit = steps.get(prod(a,b))
        assert bool(hit) == (j == k and i != l and s == t)
        if hit:
            assert hit == (i,l,s)
            closed += 1
    assert closed == 48
    print(f"PASS K4 slope test p={p} q={q} steps={len(steps)} ordered closed pairs={closed}")


if __name__ == "__main__":
    cases(4, 3)
    cases(5, 1)
    slopes()
