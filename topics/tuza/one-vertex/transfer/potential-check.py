"""Structural checks for the family in potential.md, Section 4. Standard Python."""
from collections import defaultdict
from itertools import combinations, permutations


def edge(a, b):
    assert a != b
    return frozenset((a, b))


def face(a, b, c):
    assert len({a, b, c}) == 3
    return frozenset((edge(a, b), edge(a, c), edge(b, c)))


def triangles(graph):
    adj = defaultdict(set)
    for v, w in graph:
        adj[v].add(w)
        adj[w].add(v)
    return {face(a, b, c) for a, b in graph for c in adj[a] & adj[b]}


def vertex(letter, *indices):
    return (letter,) + indices


def letter(v):
    return v[0]


def check(r):
    left, right, packed, heads = set(), set(), set(), set()
    owners, weights, native = {}, {}, defaultdict(dict)
    cycles, by_head = [], defaultdict(list)
    missing, extras, ordinary, match_faces = set(), set(), set(), set()
    match = set()
    listed, free_chain, expected_graph = set(), [], set()
    barriers = defaultdict(set)
    expected_forbidden = set()

    def add(a, b, t, weight=None):
        left.add(a)
        right.add(b)
        base = edge(a, b)
        triangle = face(a, b, t)
        assert not packed & triangle
        packed.update(triangle)
        owners[base] = (a, b, t)
        listed.add(triangle)
        if weight is not None:
            assert letter(a) == "a"
            weights[base] = weight
            native[t][a] = b

    def m(u, v, neighbors):
        assert not edge(u, v) & set().union(*match)
        match.add(edge(u, v))
        for b in neighbors:
            match_faces.add(face(b, u, v))

    for s in range(2):
        for u in range(2):
            T, Z = vertex("T", s, u), vertex("Z", s, u)
            B = [vertex("b", s, j, u) for j in range(3)]
            m(T, Z, B)
            extras.update(edge(b, Z) for b in B)
            for i in range(3):
                a = vertex("a", s, i)
                add(a, B[i], T, 2)
                for j in range(3):
                    listed.add(face(a, B[j], T))
                    if j != i:
                        barriers[a, vertex("a", s, j)].add(B[j])
        for i in range(3):
            a, c, d, e, f = (vertex(z, s, i) for z in "acdef")
            W, L, V = (vertex(z, s, i) for z in "WLV")
            b = vertex("b", s, i, 0)
            add(a, c, W, 0)
            add(d, b, W)
            add(a, f, L, -1)
            add(e, c, L)
            add(d, f, V)
            listed.update((face(a, b, W), face(a, c, L), face(a, f, V)))
            extras.add(edge(a, V))
            missing.add(edge(a, W))
            expected_forbidden.add(edge(a, f))
            free_chain.append((a, b, c, d, f, W, L, V))
            for j in range(1, r+1):
                if j == 1:
                    B = [vertex("b", s, k, u) for k in range(3) if k != i for u in range(2)]
                    B += [vertex("f", 1-s, k) for k in range(3) if k != i]
                    B += [vertex("h")]
                else:
                    B = [vertex("p", i, j, k) for k in range(1, 6)]
                tips = [vertex("R", s, i, j, k) for k in range(len(B))]
                group = []
                for k, (t, b_head) in enumerate(zip(tips, B)):
                    add(a, b_head, t, 1)
                    by_head[b_head].append(t)
                    group.append(face(a, t, tips[k-1]))
                    extras.add(edge(t, tips[k-1]))
                cycles.append(group)
                ordinary.update(group)

    for b, tips in by_head.items():
        if letter(b) == "h":
            assert len(tips) == 6
            for i in range(3):
                m(tips[i], tips[i+3], [b])
        else:
            assert len(tips) == 2
            m(*tips, [b])
    assert not (left & right)
    heads = left | right
    old = packed | extras | match
    old_faces = triangles(old)
    assert old_faces == listed | ordinary | match_faces
    assert len(owners) == 30*r+54
    assert len(ordinary) == 6*(5*r+2)
    assert len(match) == 15*r+10
    assert len(match_faces) == 15*r+18
    # Independently identify the active legs, alternates and forbidden bases.
    legs = {e for e in old if len(e & heads) == 1}
    active = set().union(*ordinary) & legs
    A = set().union(*active) & heads
    assert A == {a for a in left if letter(a) == "a"}
    required = {e for e, (a,b,t) in owners.items() if edge(a,t) in active}
    assert required == {e for e, w in weights.items() if w == 1}
    free = legs - packed
    forbidden = set()
    for base, (a,b,t) in owners.items():
        if a not in A:
            continue
        if any(base in tri and any(a in e for e in tri & free) for tri in old_faces):
            forbidden.add(base)
    assert forbidden == expected_forbidden
    for t, pairs in native.items():
        original = sum(weights[edge(a,b)] for a,b in pairs.items())
        for alt in permutations(pairs.values()):
            candidate = [edge(a,b) for a,b in zip(pairs, alt)]
            if all(e in weights for e in candidate):
                assert sum(weights[e] for e in candidate) <= original
    B_actual = defaultdict(set)
    for a in A:
        for _, (d,b,t) in owners.items():
            if d in A and d != a and edge(a,b) in owners and edge(a,t) in old:
                B_actual[a,d].add(b)
    assert all(len(w) == 2 and w <= B_actual[pair] for pair, w in barriers.items())
    assert len(barriers) == 12
    assert all(any(edge(a,b) in required and edge(d,b) in forbidden for b in right)
               for a in A for d in A if a[1] != d[1] and a[2] != d[2])
    # Check the rank proof's structural classification on the original triangles.
    x = vertex("x")
    spokes = {edge(x,a) for a in heads}
    at_x = {face(x,a,b) for a,b,_ in owners.values()}
    full_faces = triangles(old | spokes)
    assert full_faces == old_faces | at_x
    k_faces = triangles((old - match) | spokes)
    assert k_faces == (old_faces - match_faces) | at_x
    assert all(len(set().union(*t) & left) == 1 for t in k_faces)
    for a,b,c,d,f,W,L,V in free_chain:
        target = face(a,f,V)
        assert {t for t in old_faces if edge(d,V) in t or edge(d,f) in t} == {face(d,f,V)}
        assert {t for t in k_faces if edge(a,V) in t} == {target}
        assert {t for t in k_faces if edge(d,f) in t} == {face(d,f,V), face(x,d,f)}
        assert {t for t in k_faces if edge(d,b) in t} == {face(d,b,W), face(x,d,b)}
        assert {t for t in k_faces if edge(a,W) in t} == {face(a,b,W), face(a,c,W)}
        assert {t for t in k_faces if edge(a,L) in t} == {face(a,c,L), face(a,f,L)}
    for t in old_faces - {face(a,f,V) for a,b,c,d,f,W,L,V in free_chain}:
        if any(letter(v) == "Z" for v in set().union(*t)):
            assert len(t & legs & packed) == 1 and t & match
        else:
            assert len(t & legs & packed) == 2
    # Forced-base cover and a switch cover. Each odd cycle uses disjoint edges
    # from all other cycle groups, the bases and all matching-label contacts.
    retained = set(owners) | match
    used = set(owners) | set().union(*match_faces)
    for group in cycles:
        assert not (used & set().union(*group))
        used |= set().union(*group)
        assert all(sum(e in t for t in group) <= 2 for e in set().union(*group))
        for k in range(0,len(group),2):
            retained.update(group[k] & group[(k+1)%len(group)])
    assert len(retained) == 2*len(owners) + 3*r - 38
    flexible = match | missing | {edge(x,a) for a in A}
    for base, (a,b,t) in owners.items():
        flexible.add(edge(a,t) if weights.get(base,0)>0 else base)
    for cover in [retained, flexible]:
        assert cover <= old | spokes and all(t & cover for t in full_faces)
    assert len(flexible) <= 2*len(owners)
    print(r, len(owners), len(old), len(old_faces), len(k_faces), len(full_faces),
          len(retained), len(flexible))


if __name__ == "__main__":
    print("r q edges(F) triangles(F) triangles(K) triangles(G) all-bases switched")
    for r in (1, 2, 13):
        check(r)
