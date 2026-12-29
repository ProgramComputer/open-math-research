"""Exact checks from edges for six.md. Use Python 3.10 or later."""
from itertools import combinations
from collections import Counter, defaultdict

def line(a, b):
    assert a != b
    return frozenset((a, b))

def face(*t):
    return frozenset(line(a, b) for a, b in combinations(t, 2))

def triangles(g):
    nodes = sorted(set().union(*g))
    return {f for t in combinations(nodes, 3) if (f := face(*t)) <= g}

def packings(fs):
    # All edge-disjoint subsets, by increasing index, with their supports.
    order = sorted(fs, key=lambda f: sorted(set().union(*f)))
    def extend(start, used):
        yield used
        for i in range(start, len(order)):
            if not order[i] & used:
                yield from extend(i + 1, used | order[i])
    return extend(0, frozenset())

def check():
    rows = [f'a{i}' for i in range(6)]
    cols = [f'b{i}' for i in range(6)]
    private = [f'h{i}' for i in range(6)]
    U = set(rows + cols + private)
    H = set(rows)
    partner = lambda i: (i + 3) % 6
    origins = [(i, partner(i)) for i in range(3)]
    conflicts = [(i,j) for i,j in combinations(range(6),2) if i//3 == j//3]
    occupied, F, M = set(), set(), set()
    native = defaultdict(set)
    def owner(i, b, y):
        f = face(rows[i], b, y)
        assert not occupied & f
        occupied.update(f)
        native[y].add((rows[i], b))

    for i in range(6):
        owner(i, cols[partner(i)], f'R{i}')
        owner(i, private[i], f'S{i}')
        F.add(line(f'R{i}', f'S{i}'))
    for i,j in origins:
        owner(i, cols[i], f'T{i}')
        owner(j, cols[j], f'T{i}')
    for i,j in conflicts:
        owner(i, cols[j], f'W{i}{j}')
        owner(j, cols[i], f'W{i}{j}')
        for u,v in [(i,j), (j,i)]:
            owner(partner(u), cols[v], f'V{u}{v}')
            F.add(line(rows[u], f'V{u}{v}'))
    for y, group in native.items():
        if len(group) == 2:
            M.add(line(y, 'Z'+y))
            F.update(line(b, 'Z'+y) for a,b in group)
    F.update(occupied | M)
    q = len(occupied)//3
    bases = {e for e in F if e <= U}
    labels = {e for e in F if not e & U}
    assert q == len(bases) == 42
    assert all(len(e & H) == 1 for e in bases)
    assert len(M) == 9 and len(set().union(*M)) == 18
    X = {line('x', u) for u in U}
    K, G = (F-M)|X, F|X
    old, aug, large = map(triangles, (F,K,G))
    assert all(t & (bases | labels) for t in large)
    assert len(bases | labels) == 57
    print('q',q,'faces F,K,G',len(old),len(aug),len(large),'cover',len(bases | labels))

    # Partition F by connected components of its exterior graph.
    # A local bound for each component gives a global upper bound.
    groups = list(labels) + [frozenset([y]) for y in native
                             if not any(y in lab for lab in labels)]
    sizes = Counter()
    assert sum(map(len,groups)) == len(set().union(*groups))
    local_faces = []
    for group in groups:
        faces = {t for t in old if set().union(*t) & group}
        local_faces.append(faces)
        sizes[max(len(p)//3 for p in packings(faces))] += 1
    assert sum(map(len,local_faces)) == len(set().union(*local_faces)) == len(old)
    assert sum(k*v for k,v in sizes.items()) == q
    print('F component ranks',sorted(sizes.items()))

    # In K, enumerate all packings in one row at a time. Every face uses
    # exactly one row. Edge conflicts with other pairs can only reduce rank.
    assert all(len(set().union(*t) & H) == 1 for t in aug)
    kept = dict()
    for i,a in enumerate(rows):
        faces = {t for t in aug if a in set().union(*t)}
        groups = defaultdict(list)
        for p in packings(faces):
            groups[len(p)//3].append(p)
        assert max(groups) == 8
        kept[i] = groups[7] + groups[8]
        print(a,'faces',len(faces),'packings by size',sorted((k,len(v)) for k,v in groups.items()))
    checked = 0
    for i,j in origins:
        for p in kept[i]:
            for r in kept[j]:
                if len(p)+len(r) > 3*14:
                    checked += 1
                    assert p & r
    print('K incompatible excessive pairs checked',checked)

    # Infer signs and clauses directly from the reconstructed graph.
    legs = {e for e in F if len(e & U) == 1}
    free = legs - occupied
    active = set().union(*(t for t in old if t & (labels-M))) & legs
    assert set().union(*active) & U == H
    required = {line(a,b) for y,group in native.items() for a,b in group if line(a,y) in active}
    forbidden = {e for e in bases for t in old if e in t and any(l & H for l in t & free)}
    assert len(required) == len(forbidden) == 12 and not required & forbidden
    clauses = []
    for y,group in native.items():
        if len(group) < 2:
            continue
        (a,b),(d,c) = sorted(group)
        assert face(a,c,y) in old and face(d,b,y) in old
        clauses.append(({line(a,b),line(d,c)}, {line(a,c),line(d,b)}))
    relevant = sorted(set().union(*(p | n for p,n in clauses)) - required - forbidden, key=sorted)
    assert len(relevant) == 6 and len(clauses) == 9
    histogram = Counter()
    for mask in range(1<<len(relevant)):
        S = required | {e for k,e in enumerate(relevant) if mask>>k & 1}
        histogram[sum(not(p & S) and n <= S for p,n in clauses)] += 1
    assert min(histogram) == 1
    print('failed clauses per assignment',sorted(histogram.items()))

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
