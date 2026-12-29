"""Exact finite tests for exposed-cut.md. Python 3.10+, no dependencies."""

from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations, product


def edge(a, b):
    assert a != b
    return tuple(sorted((a, b)))


def triangle(*vertices):
    assert len(vertices) == len(set(vertices)) == 3
    return frozenset(edge(u, v) for u, v in combinations(vertices, 2))


def faces(graph):
    neighbors = defaultdict(set)
    for a, b in graph:
        neighbors[a].add(b)
        neighbors[b].add(a)
    return [
        (a, b, c)
        for a, b in sorted(graph)
        for c in sorted(neighbors[a] & neighbors[b])
        if c > b
    ]


def rank(triangles):
    """Exact maximum independent set in the edge-intersection graph."""
    conflicts = [
        sum(1 << j for j, u in enumerate(triangles) if len(set(t) & set(u)) >= 2)
        for t in triangles
    ]

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        d, i = max(
            ((mask & c).bit_count(), i)
            for i, c in enumerate(conflicts)
            if mask >> i & 1
        )
        if d == 1:
            return mask.bit_count()
        return max(solve(mask ^ (1 << i)), 1 + solve(mask & ~conflicts[i]))

    return solve((1 << len(conflicts)) - 1)


def old_upper(triangles, heads, graph, pendant):
    """Group by exterior component, then bound groups independently."""
    components = {v: v for v in set().union(*graph) - heads}
    for a, b in graph:
        if a in components and b in components:
            old, new = components[a], components[b]
            for t in components:
                if components[t] == old:
                    components[t] = new
    groups = defaultdict(list)
    for t in triangles:
        tips = set(t) - heads
        if not tips or tips <= pendant:
            # The optional head triangle and its pendant owners.
            key = "extra"
        else:
            (key,) = {components[v] for v in tips}
        groups[key].append(t)
    return sum(rank(group) for group in groups.values())


def augmented_upper(triangles, rows, pairs):
    """Check the upper bound independently in each prescribed group of rows."""
    groups = defaultdict(list)
    for t in triangles:
        pair = set(t) & rows
        assert len(pair) <= 1
        groups[pairs[next(iter(pair))] if pair else "extra"].append(t)
    return sum(rank(group) for group in groups.values())


def mincut(vertices, arcs, sources, sinks, min_vertices=3):
    """A split-vertex unit cut, plus pairwise disjoint trimmed paths."""
    capacity = defaultdict(int)
    large = len(vertices) + 1
    start, stop = ("source",), ("sink",)
    for v in vertices:
        capacity[("in", v), ("out", v)] = 1
    for v in sources:
        capacity[start, ("in", v)] = large
    for v in sinks:
        capacity[("out", v), stop] = large
    for u, v in arcs:
        capacity[("out", u), ("in", v)] = large
    adj = defaultdict(set)
    for u, v in capacity:
        adj[u].add(v)
        adj[v].add(u)
    flow = defaultdict(int)
    count = 0
    while True:
        parent = {start: None}
        queue = deque([start])
        while queue:
            u = queue.popleft()
            for v in sorted(adj[u]):
                if v not in parent and capacity[u, v] > flow[u, v]:
                    queue.append(v)
                    parent[v] = u
        if stop not in parent:
            break
        count += 1
        v = stop
        while v != start:
            u = parent[v]
            flow[u, v] += 1
            flow[v, u] -= 1
            v = u
    cut = {v for v in vertices if ("in", v) in parent and ("out", v) not in parent}
    paths = []
    for v in sorted(sources):
        if flow[start, ("in", v)] < 1:
            continue
        path = [v]
        while flow[("out", path[-1]), stop] < 1:
            (more,) = [
                y for x, y in arcs if x == path[-1] and flow[("out", x), ("in", y)] == 1
            ]
            assert more not in path
            path.append(more)
        end = min(i for i, x in enumerate(path) if x in sinks)
        begin = max(i for i, x in enumerate(path[:end]) if x in sources)
        paths.append(path[begin : end + 1])
    assert len(cut) == count == len(paths)
    assert len(set().union(*paths)) == sum(map(len, paths))
    assert all(len(p) >= min_vertices and set(p) & cut for p in paths)
    switches = sources - cut
    while True:
        more = {v for u, v in arcs if u in switches and v not in cut}
        if not more - switches:
            break
        switches |= more
    switches |= sources
    assert not switches & sinks
    assert all(
        u in cut or v in cut for u, v in arcs if u in switches and v not in switches
    )
    return cut, switches, paths


def matching(incidences):
    """Maximum bipartite matching and minimum vertex cover with equality checked."""
    adj = defaultdict(set)
    for left, right in incidences:
        adj[left].add(right)
    partner = {}

    def augment(left, seen):
        if left in seen:
            return False
        seen.add(left)
        for right in sorted(adj[left]):
            if right not in partner or augment(partner[right], seen):
                partner[right] = left
                return True
        return False

    for left in sorted(adj):
        augment(left, set())
    selected = {(l, r) for r, l in partner.items()}
    reach = set(adj) - set(partner.values())
    queue = deque(sorted(reach))
    while queue:
        for right in adj[queue.popleft()]:
            if partner[right] not in reach:
                queue.append(partner[right])
                reach.add(partner[right])
    lc, rc = set(adj) - reach, {r for l in reach for r in adj[l]}
    assert len(selected) == len(lc) + len(rc)
    assert all(l in lc or r in rc for l, r in incidences)
    return selected, lc, rc


def verify(name, owners, extra, labels, pairs):
    heads = {a for a, b, t in owners} | {b for a, b, t in owners}
    occupied = set().union(*(triangle(*o) for o in owners))
    q = len(owners)
    assert len(occupied) == 3 * q
    M = {edge(*label) for label in labels}
    assert len(set().union(*M)) == 2 * len(M)
    assert not set().union(*M) & heads
    assert occupied.isdisjoint(M)
    F = occupied | {edge(*s) for s in extra} | M
    X = {edge("x", a) for a in heads}
    old = faces(F)
    new = faces(F | X)
    contacts, ordinary, pages = [], [], []
    for t in old:
        h, y = set(t) & heads, set(t) - heads
        assert h
        if len(h) == 1:
            (row,) = h
            contacts.append((row, edge(*y)))
            if edge(*y) not in M:
                ordinary.append((row, edge(*y)))
        elif len(h) == 2:
            (tip,) = y
            pages.append((edge(*h), tip))
    A = {a for a, lab in ordinary}
    assert all(len(set(t) & A) == 0 for t in old if set(t) <= heads)
    assert not any(set(e) <= A for e in F)
    head_bases = set().union(*(triangle(*t) for t in old if set(t) <= heads))
    pendant = {t for a, b, t in owners if edge(a, b) in head_bases}
    assert old_upper(old, heads, F, pendant) == q
    assert augmented_upper(faces((F - M) | X), A, pairs) == q

    owner = {edge(a, b): t for a, b, t in owners}
    assert {e for e in F if set(e) <= heads} == owner.keys()
    vertices = {b for b in owner if set(b) & A}
    row = {b: next(iter(set(b) & A)) for b in vertices}
    leg = {b: (row[b], owner[b]) for b in vertices}
    base = {v: b for b, v in leg.items()}
    sources = {base[a, t] for a, lab in ordinary for t in lab}
    free = {b for b, t in pages if b in vertices and (row[b], t) not in base}
    columns = defaultdict(list)
    for a, lab in contacts:
        if lab in M and a not in A:
            columns[lab].append(a)
    exposed = set().union(*columns)
    arcs = {
        (b, base[row[b], t])
        for b, t in pages
        if b in vertices and owner[b] != t and t in exposed and (row[b], t) in base
    }
    assert not sources & free
    assert not any(b in sources and c in free for b, c in arcs)
    cut, switches, paths = mincut(vertices, arcs, sources, free)
    terminals = set()
    entries = {}
    for b, t in pages:
        if b in switches and base[row[b], t] not in switches:
            terminals.add((row[b], t))
            entries[("0terminal", row[b], t), b] = None
    for a, lab in contacts:
        both = sorted(t for t in lab if (a, t) in terminals)
        if both:
            left = ("0terminal", a, both[0])
        elif any(base.get((a, t)) in switches for t in lab):
            left = ("1head", a)
        else:
            left = ("2private", a, *lab)
        entries[left, lab] = a
    selected, lc, rc = matching(entries)
    purchased = set(rc)
    for tag, a, *rest in lc:
        if tag == "0terminal":
            purchased.add(edge(a, *rest))
        elif tag == "1head":
            purchased.add(edge("x", a))
        else:
            purchased.add(edge(*rest))
    for b in owner:
        purchased.add(edge(*leg[b]) if b in switches and ("1head", row[b]) in lc else b)
    assert purchased <= (F | X) and len(purchased) <= 2 * q
    assert all(triangle(*t) & purchased for t in new)

    skipped = {(l, b) for l, b in selected if b in switches and l[2] in exposed}
    assert len(skipped) <= len(cut)
    all_labels = sorted(columns)
    cases = double = replaced = ur = alternates = 0
    for choices in product(*(columns[lab] for lab in all_labels)):
        marked = dict(zip(all_labels, choices))
        used = set()

        def insert(t):
            tri = triangle(*t)
            assert tri <= F and tri.isdisjoint(used)
            used.update(tri)

        for left, b in selected - skipped:
            if b in marked:
                insert((marked[b], *b))
                replaced += left[0] == "0terminal"
            elif left[0] == "0terminal":
                t = left[2]
                assert t not in exposed
                insert((*base[left[1], t], t))
                ur += 1
            else:
                insert((entries[left, b], *b))
        assert len(used) == 3 * (len(selected) - len(skipped))
        second = {}
        slots = set()
        for i, path in enumerate(paths):
            for pred, v in zip(path, path[1:]):
                t = owner[v]
                assert t in exposed and v not in sources
                assert edge(row[v], t) not in used
                slots.add(t)
                available = 0
                for b in (v, pred):
                    (col,) = set(b) - A
                    assert b not in used and triangle(*b, t) <= F
                    if edge(col, t) not in used:
                        available += 1
                        second[i, edge(col, t)] = ((*b, t), b == pred)
                assert available
        assignment, _, _ = matching(second)
        assert len(assignment) == len(paths)
        for key in assignment:
            tri, shifted = second[key]
            insert(tri)
            alternates += shifted
        double += sum(set(lab) <= slots for lab in marked)
        assert len(used) == 3 * (len(selected) - len(skipped) + len(cut))
        assert 3 * len(selected) <= len(used) <= 3 * q
        cases += 1
    if name == "mixed":
        assert double and replaced and ur and alternates and head_bases
    print(
        name,
        q,
        len(paths),
        len(selected),
        len(skipped),
        len(purchased),
        cases,
        double,
        replaced,
        ur,
        alternates,
    )


def six(mixed=False, head_triangle=False, check=verify):
    I = range(6)
    a, b, h = ([letter + str(i) for i in I] for letter in "abh")
    owners, labels, extra = [], [], []
    for i in I:
        owners.extend([(a[i], b[i ^ 1], "R" + str(i)), (a[i], h[i], "S" + str(i))])
        extra.append(("R" + str(i), "S" + str(i)))
    for i, j in combinations(I, 2):
        if i ^ 1 != j and i % 2 != j % 2:
            continue
        y = "T" + str(i // 2) if i ^ 1 == j else "W" + str(i) + str(j)
        for u, v in [(i, j), (j, i)]:
            owners.append((a[u], b[u if i ^ 1 == j else v], y))
            if i ^ 1 != j:
                w = "V" + str(u) + str(v)
                owners.append((a[u ^ 1], b[v], w))
                extra.append((a[u], w))
        if not mixed:
            z = "Z" + y
            labels.append((y, z))
            extra.extend([(b[i], z), (b[j], z)])
    if mixed:
        # T0-W02 and T1-W24 each have a common column AND a common row.
        # T2-S4 has a common row only, hence two unexposed endpoints.
        owners.extend([(a[0], "g2", "Y"), ("f0", b[1], "Y")])
        labels.extend(
            [("T0", "W02"), ("T1", "W24"), ("T2", "S4"), ("W13", "Y"), ("W04", "W35")]
        )
        # The final pair has no common head and so no incidence.
    if head_triangle:
        for d, e in combinations([b[0], "g0", "g1"], 2):
            owners.append((d, e, "z" + d + e))
    check(
        "mixed" if mixed else "six", owners, extra, labels, {a[i]: i // 2 for i in I}
    )


def terminal(check=verify):
    owners = [
        tuple(t)
        for t in ["adT", "beT", "cfT", "aeR", "bfY", "cdZ", "agS", "bhL", "ciN"]
    ]
    labels = ["TW", "SP", "LQ", "NK"]
    extra = ["RS", "YL", "ZN", "bW", "dW", "gP", "hQ", "iK"]
    check("terminal", owners, extra, labels, {a: a for a in "abc"})


if __name__ == "__main__":
    assert __debug__, "Use assertions."
    print(
        "case q paths matching skipped cover choices double replaced unexposed shifted"
    )
    terminal()
    six()
    six(mixed=True, head_triangle=True)
