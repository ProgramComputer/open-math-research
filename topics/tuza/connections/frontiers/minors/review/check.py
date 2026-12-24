"""Independent finite checks for the two separation arguments. Python 3.10+."""
from functools import cache
from itertools import combinations, product


def subsets(items):
    for k in range(len(items) + 1):
        yield from map(frozenset, combinations(items, k))


def clique(vertices):
    return frozenset(combinations(sorted(vertices), 2))


def triangles(graph):
    vertices = set().union(*graph)
    return frozenset(clique(v) for v in combinations(vertices, 3) if clique(v) <= graph)


@cache
def packing(faces):
    if not faces:
        return 0
    t = next(iter(faces))
    return max(packing(faces - {t}), 1 + packing(frozenset(f for f in faces if not t & f)))


@cache
def covering(faces):
    if not faces:
        return 0
    return 1 + min(covering(frozenset(f for f in faces if e not in f)) for e in next(iter(faces)))


def clique_checks():
    for n in (4, 5):
        full = clique(range(n))
        faces = triangles(full)
        rank, cost = packing(faces), covering(faces)
        assert (rank, cost) == (n - 3, 2 * (n - 3))
        covers = [x for x in subsets(full) if len(x) == cost and all(x & f for f in faces)]
        packings = [frozenset().union(*p) for p in combinations(faces, rank)
                    if len(frozenset().union(*p)) == 3 * rank]
        assert set().union(*covers) == full
        assert not set(full).intersection(*packings)
        for vertex in range(n):
            star = {e for e in full if vertex in e}
            assert any((p & star) <= c for p in packings for c in covers)

        # On at most five vertices, distinct four-cliques share an edge.
        # Thus the prescribed supports are empty or just one complete graph.
        standard = {}
        for graph in subsets(full):
            ts = triangles(graph)
            support = frozenset().union(*ts)
            used = set().union(*support)
            if not support or (len(used) in (4, 5) and support == clique(used)):
                standard[graph] = support
                if packing(ts) == rank:
                    assert graph == full
                for e in full - graph:
                    extra = triangles(graph | {e})
                    if extra != ts:
                        assert packing(extra) == packing(ts) + 1
        for g, h in product(standard, repeat=2):
            if len(g - h) == len(h - g) == 1:
                assert standard[g] == standard[h]
        print(f"K{n}: {2 ** len(full)} restrictions, {len(standard)} with prescribed supports")


def traces(graph, rim):
    # Color the anti-Gallai graph one vertex at a time.
    conflicts = {e: set() for e in graph}
    for t in triangles(graph):
        for e in t:
            conflicts[e].update(t - {e})
    order = sorted(graph, key=lambda e: (-len(conflicts[e]), e))
    colors = {}

    def visit(i):
        if i == len(order):
            yield tuple(colors[e] for e in rim)
            return
        e = order[i]
        for c in {0, 1, 2} - {colors[f] for f in conflicts[e] if f in colors}:
            colors[e] = c
            yield from visit(i + 1)
            del colors[e]

    return set(visit(0))


def example():
    rim = ((0, 1), (1, 2), (2, 3), (0, 3))
    left = clique(range(6)) - {(0, 2), (1, 3)}
    right = frozenset(rim) | clique((0, 1, 6, 8)) | clique((1, 6, 7, 8)) | clique((2, 7, 8)) | {(3, 8)}
    assert left & right == set(rim)
    for graph, labels in ((left, [0, 1, 0, 1, 2, 3]), (right, [0, 1, 2, 1, None, None, 2, 0, 3])):
        assert all(labels[u] != labels[v] for u, v in graph)
    a, b, both = (traces(g, rim) for g in (left, right, left | right))
    assert len(a) == 3 and all(len(set(x)) == 1 for x in a)
    assert len(b) == 6 and all(x[0] != x[1] for x in b)
    assert not both and not a & b
    print("Rim traces (left, right, union):", len(a), len(b), len(both))
    for graph in (left, right, left | right):
        ts = triangles(graph)
        print(f"{len(graph)} edges, {len(ts)} triangles, packing {packing(ts)}, cover {covering(ts)}")
        assert covering(ts) <= 2 * packing(ts)


K = clique(range(4))
FACES = triangles(K)
OPPOSITES = {x for x in subsets(K) if len(x) == 2 and len(set().union(*x)) == 4}
CYCLES = {K - x for x in OPPOSITES}


def tables():
    # First profile: the retained graph is a forest or an uncharged four-cycle
    # after paying the minimum number of deletions.
    for chosen in sorted(CYCLES, key=sorted):
        def first(x, charged):
            cyclic = any(c <= x for c in FACES | CYCLES)
            t = min(len(x - y) for y in subsets(x)
                    if not any(c <= y for c in FACES | charged))
            return int(cyclic), t

        yield 1, [{x: first(x, charged) for x in subsets(K)}
                  for charged in ({chosen}, CYCLES - {chosen})]

    # Second profile: use degrees and matching size in the retained graph.
    a, b = {}, {}
    for x in subsets(K):
        deg = [sum(v in e for e in x) for v in range(4)]
        match = max(len(y) for y in subsets(x) if len(set().union(*y)) == 2 * len(y))
        a[x] = match, len(x) - 1 - int(max(deg) == 3)
        value = int(max(deg) == 3 or bool(triangles(x))) + int(len(x) == 6)
        b[x] = value, value
    yield 2, [a, b]


def profile_checks():
    for drop, (a, b) in tables():
        join = {}
        for x in subsets(K):
            # Allow unused edges and different retained sets on each side.
            pairs = list(product(subsets(x), repeat=2))
            q = max(a[u][0] + b[v][0] for u, v in pairs if not u & v)
            t = min(a[u][1] + b[v][1] + len(x - (u & v)) for u, v in pairs)
            join[x] = q, t
        assert join[K] == (drop, 2 * drop + 1)
        for z in a, b, join:
            assert z[frozenset()][0] == 0
            for x, (q, t) in z.items():
                if z is not join or x != K:
                    assert t <= 2 * q
                for y in subsets(x):
                    assert 0 <= q - z[y][0] <= len(x - y)
                    assert 0 <= t - z[y][1] <= len(x - y)
                assert t == min(z[y][1] + len(x - y) for y in subsets(x) if not triangles(y))
                for f in triangles(x):
                    assert q > z[x - f][0]
        if drop == 2:
            tight = [{x for x, (q, t) in z.items() if len(x) <= 3 and t == 2 * q}
                     for z in (a, b)]
            assert tight[0] == FACES and not tight[0] & tight[1]
        label = f", charged cycle {sorted(next(c for c in CYCLES if a[c][1]))}" if drop == 1 else ""
        print(f"Numerical profile {drop}{label}: 64 subsets, join {join[K]}")


def disjunction():
    # Lower bound from one boundary triangle and a disjoint singleton gain.
    def lower(x, gains):
        return max(int(bool(x & gains)),
                   max((1 + int(bool((x - t) & gains)) for t in triangles(x)), default=0))

    total, patterns, exceptional = 0, 0, 0
    for s in subsets(K):
        small = [x for x in subsets(s) if len(x) <= 3]
        for d in (1, 2):
            if len(s) < 2 * d + 1:
                continue
            total += 1
            for a, b in product(subsets(s), repeat=2):
                patterns += 1

                def upper(x, own, other):
                    bound = d - lower(s - x, other)
                    if len(x) <= 1:
                        bound = min(bound, int(bool(x & own)))
                    return bound

                # Infeasible gains or a forced common tight set end this branch.
                if any(len(s - x) + 2 * (upper(x, a, b) + upper(x, b, a)) <= 2 * d + 1
                       for x in small):
                    continue
                if any(lower(x, a) + lower(s - x, b) > d for x in subsets(s)):
                    continue
                exceptional += 1
                assert d == 2 and s == K and {a, b} == {s, frozenset()}
                # Orient the two sides so P has every singleton gain.
                p, q = s, frozenset()
                for t in FACES:
                    # No common tight set forces BOTH star gains to be one.
                    star = K - t
                    assert upper(star, p, q) == upper(star, q, p) == 1
                    assert len(t) + 2 <= 2 * d + 1
                    # Hence the complementary face gain on P is at most one.
                    assert d - 1 == 1 and lower(t, p) == 1
                    for e in t:
                        pair = t - {e}
                        assert upper(pair, p, q) == 1 and upper(pair, q, p) == 0
                    # Pair costs u,v obey u<=2, v<=0, u+v>=1.
                    # Face cost on P is 1+min(u) and at most two.
                    possible = [(u, v) for u in (1, 2) for v in (-1, 0) if u + v >= 1]
                    for costs in product(possible, repeat=3):
                        face_cost = 1 + min(u for u, v in costs)
                        if face_cost <= 2:
                            assert face_cost == 2 and (1, 0) in costs
    assert (total, patterns, exceptional) == (49, 25600, 2)
    print(f"Separator: {total} labeled cases, {patterns} singleton patterns, {exceptional} exceptional orientations")


def adjacency_checks(n):
    # Abstract gain functions and boundary traces. A trace is the nonempty
    # intersection of a triangle of C+S with S, including triangles in S.
    s = frozenset(range(n))
    groups = list(subsets(s))
    small = [x for x in groups if len(x) <= 3]
    single = [x for x in groups if len(x) == 1]
    pairs = [x for x in groups if len(x) == 2]

    def monotone(i, yes):
        if i == len(groups):
            yield yes
            return
        x = groups[i]
        if x:
            yield from monotone(i + 1, yes | {x})
        if not any(y < x for y in yes):
            yield from monotone(i + 1, yes)

    # All contacts, those meeting C, have a one- or two-edge trace.
    # All elements of S occurring in contacts collectively separate C from D.
    # Hitting each such triangle once would not suffice in J.
    all_traces = []
    for contacts in subsets(single + pairs):
        if len(set().union(*contacts)) < 3:
            continue
        all_traces.append(contacts)
        # Two distinct triangles use at least five edges, and the pair
        # of S-edges in a contact cannot also lie in a triangle of S.
        for t in groups:
            if len(t) == 3 and not any(len(y) == 2 and y <= t for y in contacts):
                all_traces.append(contacts | {t})

    def valid(a, b, tight, traces):
        # A gain must pack a triangle hitting the interface.
        if any(not any(y <= x for y in traces) for x in a):
            return False
        for x in tight:
            # Every used edge can be included in a minimum cover of C+x.
            for y in traces:
                if y <= x:
                    for e in y:
                        z = x - {e}
                        if len(s - z) + 2 * (x in a) - 1 + 2 * (z in b) < 3:
                            return False
                # A single restored edge completing a triangle forces a gain.
                if len(y - x) == 1 and (x in a or (x | y) not in a):
                    return False
            # No triangle edge is lost under a one-edge exchange or a
            # rank-preserving restriction with prescribed clique supports.
            for z in tight:
                if (len(x - z) == len(z - x) == 1 or
                        (z < x and (z in a) == (x in a))):
                    if any(y <= x and not y <= z for y in traces):
                        return False
            # With all singleton contacts present, every edge of C has a
            # supporting triangle, since C is connected and nonsingleton.
            if any(len(y) == 1 and not y <= x for y in traces):
                continue
            for y in traces:
                z = x | y
                if len(y) != 2 or z == x:
                    continue
                if any(t != y and t <= z and not t <= x for t in traces):
                    continue
                # Two edges determine at most one triangle. Its C-edge can
                # be bought at no extra cost by choosing a minimum cover.
                if len(s - z) + 2 * (x in a) + 2 * (z in b) < 3:
                    return False
        return True

    counts = 0
    for a, b in product(monotone(0, set()), repeat=2):
        if any(s - x in b for x in a):
            continue
        bound = {x: len(s - x) + 2 * ((x in a) + (x in b)) for x in groups}
        if min(bound.values()) < 3:
            continue
        counts += 1
        # Tightness propagates upwards at equal packing rank.
        tight = [x for x in small if any(y <= x and bound[y] == 3 and
                                         (y in a) == (x in a) for y in groups)]
        for traces in all_traces:
            assert not valid(a, b, tight, traces), (a, b, tight, traces)
    assert (counts, len(all_traces)) == {3: (2, 46), 4: (168, 1409)}[n]
    print(f"Adjacency cut {n}: {counts} gain pairs by {len(all_traces)} trace families, no survivors")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    clique_checks()
    example()
    profile_checks()
    disjunction()
    adjacency_checks(3)
    adjacency_checks(4)
    print("PASS")
