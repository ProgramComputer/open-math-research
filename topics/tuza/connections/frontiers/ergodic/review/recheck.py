"""Independent checks of incidence lift realization and the local estimate.

Use Python 3.10+ with assertions enabled. No dependencies or input files.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def pairs(seq):
    return tuple(combinations(sorted(seq), 2))


def base(edges):
    """Point projections, block projections and the three neighbors per block."""
    points = sorted(edges)
    idx = {e: i for i, e in enumerate(points)}
    blocks = [t for t in combinations(sorted(set().union(*points)), 3)
              if set(pairs(t)) <= idx.keys()]
    return points, blocks, [tuple(idx[e] for e in pairs(t)) for t in blocks]


class Partition:
    def __init__(self, size):
        self.parent = list(range(size))

    def root(self, a):
        p = self.parent
        while p[a] != a:
            p[a] = p[p[a]]
            a = p[a]
        return a

    def join(self, a, b):
        x, y = self.root(a), self.root(b)
        self.parent[x] = y
        return x != y


def cycle_bits(H, reuse=False):
    """Use only cotree bits. Zeroing tree bits fixes the gauge on one component."""
    P, T, rows = H
    c = Partition(len(P) + len(T))
    mask, count = {}, 0
    for i, row in enumerate(rows):
        for j in row:
            if not c.join(i + len(P), j):
                mask[i, j] = 1 << count
                count += 1
    if reuse:
        # Distinct components may independently reuse the same bit positions.
        counts = Counter()
        for i, j in mask:
            root = c.root(j)
            mask[i, j] = 1 << counts[root]
            counts[root] += 1
    return mask


def expand(H, n, transform):
    """Index copies consecutively in each fiber, starting at sheet zero."""
    P, T, rows = H
    Q = [e for e in P for _ in range(n)]
    U = [t for t in T for _ in range(n)]
    A = [tuple(j*n + transform(i, j, k) for j in row)
         for i, row in enumerate(rows) for k in range(n)]
    return Q, U, A


def realize(H):
    """Glue only edge ends, then enumerate every actual triangle in the simple graph."""
    P, T, rows = H
    corners = Partition(2*len(P))
    for t, (ab, ac, bc) in zip(T, rows):
        assert (P[ab], P[ac], P[bc]) == pairs(t)
        corners.join(2*ab, 2*ac)
        corners.join(2*ab+1, 2*bc)
        corners.join(2*ac+1, 2*bc+1)
    vertex_type, endpoint = {}, []
    adj = {}
    for i, e in enumerate(P):
        a, b = corners.root(2*i), corners.root(2*i+1)
        for v, x in zip((a, b), e):
            assert vertex_type.setdefault(v, x) == x
        assert a != b and b not in adj.setdefault(a, {})
        adj[a][b] = i
        endpoint.append((a, b))
    # All edges go from smaller to larger vertex type. Enumerate common out-neighbors.
    listed = set(rows)
    assert len(listed) == len(rows)
    for ab, (a, b) in enumerate(endpoint):
        for c, bc in adj.get(b, {}).items():
            if c in adj[a]:
                listed.remove((ab, adj[a][c], bc))
    assert not listed


def family():
    """Sweep all 5-vertex bases up to cycle rank 3 and two denser bases."""
    hist = Counter()
    K = pairs(range(5))
    for m in range(1 << len(K)):
        H = base([e for i, e in enumerate(K) if m >> i & 1])
        bits = cycle_bits(H)
        if len(bits) > 3 and m not in (1022, 1023):
            continue
        for f in range(1 << len(bits) if len(bits) <= 6 else 1):
            L = expand(H, 2, lambda i, j, k: k ^ int(bool(bits.get((i, j), 0) & f)))
            B = cycle_bits(L)
            # Avoid paying twice for disconnected sheets with equal voltage maps.
            if not f:
                L, B = H, bits
            P = expand(L, 1 << len(B), lambda i, j, k: k ^ B.get((i, j), 0))
            realize(P)
            hist[len(bits)] += 1
    assert hist == {0: 943, 1: 30, 3: 440, 6: 64, 11: 1}
    print('Realizations by base cycle rank', sorted(hist.items()))


def girth(H):
    P, T, rows = H
    adj = [[] for _ in range(len(P)+len(T))]
    for t, row in enumerate(rows, len(P)):
        for p in row:
            adj[t].append(p)
            adj[p].append(t)
    best = float('inf')
    for src in range(len(adj)):
        dist = {src: 0}
        parent = {}
        queue = [src]
        for a in queue:
            if 2*dist[a] >= best:
                break
            for b in adj[a]:
                if b not in dist:
                    parent[b] = a
                    dist[b] = dist[a]+1
                    queue.append(b)
                elif parent.get(a) != b:
                    best = min(best, dist[a]+dist[b]+1)
    return best


def optima(name, H, x, y, rounds, q=2):
    """Use x/2, y/q as primal and dual witnesses on a 2q-sheet product."""
    P, T, rows = H
    assert len(x) == len(T) and len(y) == len(P) and q*sum(x) == 2*sum(y)
    assert set(x) <= {0, 1, 2} and set(y) <= set(range(q+1))
    used = [0]*len(P)
    shifts = {}
    for i, row in enumerate(rows):
        paid = 0
        # For the uniform thirds on K4, put opposite edges on the same sheet.
        ordered = row if q == 2 else sorted(row, key=lambda j: P[j][0] ^ P[j][1])
        for j in ordered:
            shifts[i, j] = used[j], paid
            used[j] += x[i]
            paid += y[j]
            assert used[j] <= 2
        assert paid >= q

    def permute(i, j, k):
        a, b = divmod(k, q)
        h, s = shifts[i, j]
        return q*((a+h) % 2) + (b-s) % q

    L = expand(H, 2*q, permute)
    X = [k//q < z for z in x for k in range(2*q)]
    Y = [k%q < z for z in y for k in range(2*q)]
    values = [girth(L)]
    for _ in range(rounds):
        B = cycle_bits(L, reuse=True)
        n = 1 << max(B.values(), default=0).bit_length()
        assert n <= 4096
        L = expand(L, n, lambda i, j, k: k ^ B.get((i, j), 0))
        X = [b for b in X for _ in range(n)]
        Y = [b for b in Y for _ in range(n)]
        realize(L)
        Q, U, A = L
        # Independent integer witnesses give matching objective bounds.
        assert all(any(Y[j] for j in row) for row in A)
        assert len({j for b, row in zip(X, A) if b for j in row}) == 3*sum(X)
        assert sum(X) == sum(Y)
        sheets = len(Q)//len(P)
        for original, lifted, flags, target, d in [(P, Q, Y, y, q), (T, U, X, x, 2)]:
            f = Counter(e for e, b in zip(lifted, flags) if b)
            assert all(d*f[e] == z*sheets for e, z in zip(original, target))
        # Check value and sheet counts in each connected component.
        C = Partition(len(Q)+len(U))
        for i, row in enumerate(A, len(Q)):
            for j in row:
                C.join(i, j)
        counts = {}
        for i, e in enumerate(Q + U):
            counts.setdefault(C.root(i), Counter())[e] += 1
        covers = Counter(C.root(i) for i, b in enumerate(Y) if b)
        packs = Counter(C.root(i) for i, b in enumerate(X, len(Q)) if b)
        for c, hist in counts.items():
            assert set(hist) == set(P + T) and len(set(hist.values())) == 1
            assert covers[c] == packs[c] == Fraction(sum(x), 2)*hist[P[0]]
        values.append(girth(L))
        assert values[-1] > values[-2]
        if q == 3:
            assert len(counts) == 3
            assert all(len({e for i, e in enumerate(Q) if C.root(i) == c and Y[i]}) == 2
                       for c in counts)
    print(name, 'girths', values, 'final sheets', sheets, 'packing and cover', sum(X),
          'per sheet', Fraction(sum(X), sheets))


def local():
    # The one-layer count for a given k is the number of k-sets avoiding triples.
    # Re-derive by splitting according to the number of pairs selected.
    for n in (3, 6, 9, 12):
        hist = Counter(sum(s) for s in product((0, 1), repeat=n)
                       if all(sum(s[i:i+3]) < 3 for i in range(0, n, 3)))
        for k in range(n+1):
            exact = sum(comb(n//3, b)*comb(n//3-b, k-2*b)*3**(k-b)
                        for b in range(min(k//2, n//3)+1))
            assert exact == hist[k]
    # Compare exp(750B) and exp(750H) without a logarithm.
    t = Fraction(4, 7)
    p = Fraction(249, 750)
    beta = sum(comb(3, k)*t**k for k in range(3))**250 / t**249
    entropy = 1 / (p**249 * (1-p)**501)
    assert beta**45 < entropy**44 and beta**44 > entropy**43
    assert 1-p > Fraction(2, 3)
    print('Subset counts and exact entropy signs pass')


def field():
    # At s=2, use F_181[t]/(t^3-2). A cubic with no root is irreducible.
    prime = 181
    assert all(prime % i for i in range(2, prime))
    assert all(pow(i, 3, prime) != 2 for i in range(prime))
    assert pow(3, 45, prime) == 1 and pow(3, 15, prime) != 1 and pow(3, 9, prime) != 1
    # Only degree <= 2 occurs here. Form constant and linear matrix coefficients.
    U = [(1, a) for a in (2, 5, 7)]
    mats = []
    for i, u in enumerate(U):
        for j in range(1, 45):
            scale = pow(3, j, prime)-1
            A = [[(int(h == k) + scale*u[h]*int(k == 0),
                   scale*u[h]*(-u[1], 1)[k]) for k in range(2)] for h in range(2)]
            assert any(v[1] % prime for row in A for v in row)
            mats.append((i, A))
    tested = 0
    for (i, A), (j, B) in product(mats, repeat=2):
        # Reconstruct the full quadratic term of the product independently.
        nonzero = any(sum(A[h][a][1]*B[a][k][1] for a in range(2)) % prime
                      for h, k in product(range(2), repeat=2))
        assert nonzero == (i != j)
        tested += int(nonzero)
    print('Reduced products checked at d = 45, s = 2', len(mats), tested)


if __name__ == '__main__':
    assert __debug__
    local()
    field()
    K4 = base(pairs(range(4)))
    W = base(pairs((0, 1)) + tuple((0, i) for i in range(2, 6)) +
             tuple((i, i+1) for i in range(1, 5)) + ((1, 5),))
    optima('W5', W, [1]*5, [int(0 in e) for e in W[0]], 3)
    optima('K4', K4, [1]*4, [int((a+b)%2) for a, b in K4[0]], 1)
    optima('K4 thirds', K4, [1]*4, [1]*6, 1, q=3)
    family()
    print('PASS')
