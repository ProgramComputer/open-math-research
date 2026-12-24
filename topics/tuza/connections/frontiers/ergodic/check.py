"""Small independent sanity checks for the four arguments. Use Python 3.10+, no -O."""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product


def numerical():
    q = Fraction(83, 250)
    t = Fraction(4, 7)
    base = 1 + 3*t + 3*t*t
    for d in (44, 45):
        value = (base**(250*d) * t**(-249*d)
                 * q**(249*(d-1)) * (1-q)**(501*(d-1)))
        assert (value < 1) == (d == 45)
    assert 1-q > Fraction(2, 3)
    # Check directions and leading scalars in the displayed matrix construction.
    p = 181
    assert all(p % j for j in range(2, 14))
    z = next(a for a in range(2, p)
             if pow(a, 45, p) == 1 and all(pow(a, j, p) != 1 for j in range(1, 45)))
    U = [(1, 0), (0, 1), (1, 1)]
    W = [(1, 0), (0, 1), (1, 0)]
    B = [(0, 1), (1, 0), (1, -1)]
    for i in range(3):
        assert sum(x*y for x, y in zip(W[i], U[i])) == 1
        for j in range(3):
            scalar = sum(x*y for x, y in zip(B[i], U[j])) % p
            assert (scalar == 0) == (i == j)
    print("entropy comparison: 45 succeeds, 44 fails at chosen q,t. Field data:", p, z)


def pair(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def triangles(edges):
    adj = defaultdict(set)
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return {tuple(sorted((a, b, c))) for a, b in edges for c in adj[a] & adj[b]}


def cosets(d):
    # A small test group with three generators and three central coordinates.
    # The operation uses a bilinear cross term, so it is associative.
    cross = [(0, 1), (0, 2), (1, 2)]
    def mul(x, y):
        return tuple((x[i]+y[i]) % d for i in range(3)) + tuple(
            (x[3+k]+y[3+k]+x[i]*y[j]) % d for k, (i, j) in enumerate(cross))
    elts = list(product(range(d), repeat=6))
    names = {}
    cos = {}
    for missing in range(3):
        gens = [tuple(int(k == j) for k in range(6))
                for j in range(3) if j != missing]
        for x in elts:
            if (x, missing) in cos:
                continue
            idx = len(names)
            bag = {x}
            todo = [x]
            while todo:
                a = todo.pop()
                for g in gens:
                    b = mul(a, g)
                    if b not in bag:
                        bag.add(b)
                        todo.append(b)
            assert len(bag) == d**3
            names[idx] = bag
            for y in bag:
                assert (y, missing) not in cos
                cos[y, missing] = idx
    predicted = {tuple(cos[x, j] for j in range(3)): sum(x[:3]) % d for x in elts}
    edges = {e for tri in predicted for e in combinations(tri, 2)}
    assert len(predicted) == d**6 and len(edges) == 3*d**5
    assert triangles(edges) == set(predicted)
    seen = Counter((e, layer) for tri, layer in predicted.items()
                   for e in combinations(tri, 2))
    assert len(seen) == d*len(edges) and max(seen.values()) == 1
    print("coset check: d, vertices, edges, triangles", d, len(names), len(edges), len(predicted))


def parity_test(k, permutations):
    # Lift of B(K4). A triple node has one neighbor over each of its three edges.
    # An incidence from triple type t to edge type e applies its permutation.
    pts = {}
    inc = {}
    adj = defaultdict(list)
    for t in combinations(range(4), 3):
        for e in combinations(t, 2):
            for j, pj in enumerate(permutations[t, e]):
                a, b = (t, j), (e, pj)
                pts[b] = e
                i = len(inc)
                inc[a, b] = i
                adj[a].append((b, i))
                adj[b].append((a, i))
    # Retain a single component of the parity lift. Do not enumerate the
    # ambient elementary abelian group, which has 2^(12k) elements.
    start = (next(iter(pts)), 0)
    seen = {start}
    todo = deque([start])
    links = defaultdict(list)
    while todo:
        v, mask = todo.popleft()
        for w, i in adj[v]:
            dest = (w, mask ^ (1 << i))
            links[v, mask].append(dest)
            if dest not in seen:
                seen.add(dest)
                todo.append(dest)
    # Glue endpoint components directly, retaining the base-vertex type.
    label = {}
    n = 0
    for corner in range(4):
        for root in seen:
            if corner not in root[0][0] or (root, corner) in label:
                continue
            label[root, corner] = n
            todo = [root]
            while todo:
                here = todo.pop()
                for there in links[here]:
                    if corner in there[0][0] and (there, corner) not in label:
                        label[there, corner] = n
                        todo.append(there)
            n += 1
    es = {v: pair(*(label[v, c] for c in v[0][0])) for v in seen if v[0] in pts}
    assert len(es) == len(set(es.values()))
    tri = set()
    for v in seen:
        if v in es:
            continue
        f = tuple(sorted(label[v, c] for c in v[0][0]))
        assert f not in tri
        tri.add(f)
        assert {es[w] for w in links[v]} == set(combinations(f, 2))
    assert triangles(set(es.values())) == tri
    return n, len(es), len(tri)


def all_lift_tests():
    # Bijective relabeling at a point or block can set the permutations
    # on a chosen spanning tree to identities. B(K4) has cycle rank 3.
    incidences = [(t, e) for t in combinations(range(4), 3) for e in combinations(t, 2)]
    parent = {}
    def find(x):
        while parent.setdefault(x, x) != x:
            x = parent[x]
        return x
    extra = []
    for a, b in incidences:
        if find(a) == find(b):
            extra.append((a, b))
        else:
            parent[find(a)] = find(b)
    assert len(extra) == 3
    from itertools import permutations
    for k in (2, 3):
        out = Counter()
        for vals in product(list(permutations(range(k))), repeat=3):
            amap = dict.fromkeys(incidences, tuple(range(k)))
            amap.update(zip(extra, vals))
            out[parity_test(k, amap)] += 1
        print("K4 lift check: sheets, normalized choices, component sizes", k, sum(out.values()), dict(out))


def strips(n):
    E, H, copies, cov, packing = set(), set(), [], set(), []
    cur = n
    for i in range(n):
        for step in (1, 2):
            u, v = i, (i+step) % n
            h = pair(u, v)
            H.add(h)
            E.add(h)
            if step == 1 and i % 2 == 0:
                cov.add(h)
            for j in range(step):
                w = cur
                cur += 1
                if j == 0:
                    packing.append(tuple(sorted((u, v, w))))
                for x in (u, v):
                    V = (x, w, cur, cur+1)
                    cur += 2
                    copies.append(V)
                    E.update(combinations(V, 2))
                    cov.add(pair(x, w))
                    cov.add(pair(*V[-2:]))
                    packing.append((x, V[-2], V[-1]))
    assert len(copies) == 6*n and len(E) == 38*n
    tri = triangles(E)
    assert len(tri) == 28*n
    loads = Counter(e for t in tri for e in combinations(t, 2))
    assert max(loads.values()) == 3 and all(loads[e] == 3 for e in H)
    assert len(cov) == 12*n+(n+1)//2 and cov <= E
    assert all(cov.intersection(combinations(t, 2)) for t in tri)
    assert set(packing) <= tri and len(packing) == 8*n
    assert len({e for t in packing for e in combinations(t, 2)}) == 3*len(packing)
    print("strip K4: n, edges, triangles, cover, packing", n, len(E), len(tri), len(cov), len(packing))


def twins():
    # Underlying graph is the Petersen graph with the standard 5-spoke matching.
    base = {pair(i, (i+1) % 5) for i in range(5)}
    base.update(pair(i+5, 5+(i+2) % 5) for i in range(5))
    match = {pair(i, i+5) for i in range(5)}
    base.update(match)
    out = []
    for all_switch in (False, True):
        edges = {pair(2*i+b, 2*j+(b ^ int(all_switch or (i, j) == (0, 1))))
                 for i, j in base for b in (0, 1)}
        predicted = {pair(2*i+b, 2*j+(b ^ int(all_switch)))
                     for i, j in match for b in (0, 1)}
        assert predicted <= edges and len(set(sum(predicted, ()))) == 20
        assert not triangles(edges)
        adj = {i: set() for i in range(20)}
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
        seen = {0}
        for _ in range(20):
            seen |= set().union(*(adj[x] for x in seen))
        assert len(seen) == 20
        # The cone packs 10 via the matching. Exhaust independent sets.
        def alpha(S):
            if not S:
                return 0
            x = min(S)
            rem = S - {x}
            return max(alpha(rem), 1+alpha(rem - adj[x]))
        tau = 20 - alpha(seen)
        out.append(tau)
        # Construct the cone and inspect the complete incidence list.
        full = edges | {(x, 20) for x in range(20)}
        tri = triangles(full)
        assert tri == {(x, y, 20) for x, y in edges}
        inc = defaultdict(set)
        for t in tri:
            for e in combinations(t, 2):
                inc[t].add(e)
                inc[e].add(t)
        def proj(o):
            return tuple(i//2 for i in o)
        # The Petersen graph has girth five. In the cone incidence graph
        # each projected ball of radius four is an injectively labeled tree.
        hist = Counter()
        for u in inc:
            ball = {u}
            for _ in range(4):
                ball |= set().union(*(inc[x] for x in ball))
            assert len({proj(x) for x in ball}) == len(ball)
            hist[proj(u), frozenset((proj(x), proj(y)) for x in ball
                                    for y in inc[x] & ball)] += 1
        if not all_switch:
            ref = hist
        else:
            assert hist == ref
    assert out[0] > out[1] == 10
    print("Petersen doubles: packing 10 each, exact covers", *out)


if __name__ == "__main__":
    assert __debug__
    numerical()
    for d in (2, 3, 5):
        cosets(d)
    all_lift_tests()
    twins()
    for n in (7, 8, 9, 16):
        strips(n)
    print("PASS")
