"""Independent finite checks. Python 3.10 or later, assertions enabled."""
from itertools import combinations, combinations_with_replacement, count, product


def edges(vertices):
    vs = tuple(vertices)
    assert len(vs) == len(set(vs))
    return {frozenset(p) for p in combinations(vs, 2)}


def union(parts):
    return set().union(*(edges(x) for x in parts))


def packing(triangles):
    assert all(len(t) == 3 for t in triangles)
    return len(union(triangles)) == 3 * len(triangles)


def units():
    # Compute attainable edge sets, without using the stated recipes.
    for size in (4, 5):
        vs = range(size)
        w = size - 3
        all_edges = edges(vs)
        faces = list(combinations(vs, 3))
        packs = [union(p) for p in combinations(faces, w) if packing(p)]
        covers = [set(c) for cost in range(2*w, 3*w+1)
                  for c in combinations(all_edges, cost)
                  if all(set(c) & edges(t) for t in faces)]
        for a, b in combinations(all_edges, 2):
            can_free = any({a, b}.isdisjoint(p) for p in packs)
            assert can_free == (size == 5 or bool(a & b))
        count = 0
        for p in packs:
            assert p in covers
            for n in range(2*w+1):
                for req in combinations_with_replacement(p, n):
                    assert any(set(req) <= c and len(c) <= 2*w+n//2 for c in covers)
                    count += 1
        print(f"K{size}: {len(packs)} packings, {count} request multisets")


def matches(pool='cds', rem='efu'):
    # Each letter on the right may coincide with one label on the left.
    if not rem:
        yield ''
    else:
        for x in pool + rem[0]:
            for suffix in matches(pool.replace(x, ''), rem[1:]):
                yield x + suffix


def second_exchange():
    # Keep p,q,l,n fresh, as forced by tip uniqueness and the shared units.
    total = retained = ordinary = equal = mixed = 0
    for (h,g), (j,i), (e,f,u) in product(('za','az'), ('zb','bz'), matches()):
        total += 1
        orig = ['zab', h+'cd', j+e+f, 'btp', 'dsp', 'atl', f+u+'l']
        demand = ['zac', 'zb'+e]
        cl = ['zabt', h+'cds', j+e+f+u, 'btpq', 'dspq', 'atln', f+u+'ln']
        graph = union(cl + demand)
        needed = ['zt', 'at', 'bt', 'cs', 'ds', h+'s', e+u, f+u, j+u,
                  g+'c', i+e]
        if not packing(orig) or not packing(demand) or union(orig[:3]) & union(needed):
            continue
        retained += 1
        # Test the listed replacement even without imposing all unit or tip axioms.
        pages = [h+'ds', j+f+u]
        if packing(demand + pages):
            ordinary += 1
        else:
            if h == j == 'z':
                assert u == 's'
                equal += 1
            else:
                assert (h == 'z' and e == 's') or (j == 'z' and u == 'c')
                mixed += 1
            if h == 'z':
                pages[0] = 'cds'
            else:
                pages[1] = e+f+u
        new = demand + pages + ['btp', 'dpq', 'atl', f+'ln']
        assert len(new) == len(orig)+1 and packing(new) and union(new) <= graph
    assert total == 136 and equal and mixed and ordinary
    print(f"Second exchange: {total} identifications, {retained} retained, "
          f"{ordinary} direct, {equal} repeated tip, {mixed} mixed")


def can_repack(cliques, avoid):
    # In each of these four-cliques pick a face disjoint from the earlier choices.
    if not cliques:
        return True
    for t in combinations(cliques[-1], 3):
        es = edges(t)
        if not es & avoid and can_repack(cliques[:-1], avoid | es):
            return True
    return False


def triples():
    # Up to permuting indices the single packed private spoke is at index 0.
    # Add one K4 per packed spoke. Allow a second K4 on the opposite edge pq.
    vs, xs = 'abc', 'xyz'
    orig = ['bcx', 'acy', 'abz']
    count = alternate = 0
    for tips in ('ttt', 'tts', 'tst', 'tss', 'tsu'):
        term = sorted({v + tips[i] for i in range(3) for v in vs if v != vs[i]})
        private = [x+t for x,t in zip(xs, tips)]
        for bits in product((0, 1), repeat=len(term)+1):
            paid = [s for s, use in zip(term, bits) if use]
            if bits[-1]:
                paid.append(private[0])
            blocks = [None]
            if bits[-1]:
                blocks += [s for s in paid if s[0] == 'a' and s[1] != tips[0]]
            for block in blocks:
                fresh = iter('ABCDEFGHIJKLMNOPQRSTUV')
                cliques = [s + ('pq' if s in (private[0], block)
                                else next(fresh)+next(fresh)) for s in paid]
                assert packing(orig+[q[:3] for q in cliques])
                orders = [(1,2,0), (2,0,1), (1,2,1)]
                for k, order in enumerate(orders):
                    insert = ['abc'] + [xs[i]+tips[i]+vs[j] for i,j in enumerate(order)]
                    if packing(insert) and can_repack(cliques, union(insert)):
                        break
                else:
                    raise AssertionError((tips, paid, block))
                count += 1
                if k == 2:
                    assert tips == 'tss' and block == 'as'
                    alternate += 1
    assert alternate
    print(f"Three owners: {count} spoke configurations, {alternate} need the last assignment")


def check_realization(n, H):
    ids = count()
    v, p, q = next(ids), next(ids), next(ids)
    cliques, pack, expected_units, initial = [], [], set(), set()
    vertices = []
    for i in range(n):
        a,b,t,j,k = (next(ids) for _ in range(5))
        vertices.append(a)
        cliques.extend([(v,a,b,t), (b,t,p,q), (v,t,j,k)])
        pack.extend([(v,a,b), (b,t,p), (v,t,j)])
        expected_units.update(map(frozenset, cliques[-2:]))
        initial.add(frozenset((a,b)))
    for i,j in H:
        a,c = vertices[i], vertices[j]
        d,s,l,m = (next(ids) for _ in range(4))
        cliques.extend([(a,c,d,s), (a,s,l,m)])
        pack.extend([(a,c,d), (a,s,l)])
        expected_units.add(frozenset(cliques[-1]))
        initial.add(frozenset((c,d)))
    assert packing(pack)
    E, P = union(cliques), union(pack)
    adj = {x:set() for x in range(next(ids))}
    for a,b in E:
        adj[a].add(b)
        adj[b].add(a)
    tris, fours = set(), set()
    for a,b in E:
        common = adj[a] & adj[b]
        for c in common:
            tris.add(frozenset((a,b,c)))
            for d in common & adj[c]:
                fours.add(frozenset((a,b,c,d)))
                assert not common & adj[c] & adj[d]
    assert fours == set(map(frozenset, cliques))
    units = {Q for Q in fours if len(edges(Q) & P) == 3
             and any(set(t) <= Q for t in pack)}
    assert units == expected_units
    owners = [t for t in pack if not any(set(t) <= Q for Q in units)]
    D = union(owners)
    left = {}
    for a,b in E-D:
        left.setdefault(a, set()).add(b)
        left.setdefault(b, set()).add(a)
    marks = set()
    for t in owners:
        tips = set.intersection(*(left[x] for x in t))
        assert len(tips) == 1
        tip = tips.pop()
        marks.update(frozenset(t)-{x} for x in t if frozenset((x,tip)) in P)
    assert initial <= marks
    positions = [frozenset((v,a)) for a in vertices]
    assert marks-initial == set(positions)
    residual = set()
    for t in tris-set(map(frozenset, pack)):
        meet = edges(t) & D
        assert len(meet) != 2
        if len(meet) == 3:
            assert not meet & initial and len(meet & marks) == 2
            residual.add(frozenset(meet & marks))
    assert residual == {frozenset((positions[i],positions[j])) for i,j in H}


def realizations():
    checked = 0
    for n in range(6):
        choices = list(combinations(range(n), 2))
        for k in range(len(choices)+1):
            for H in combinations(choices,k):
                if any(set(combinations(t,2)) <= set(H) for t in combinations(range(n),3)):
                    continue
                check_realization(n, H)
                checked += 1
    print(f"Triangle-free inputs on 0 to 5 labeled vertices: {checked}")


if __name__ == '__main__':
    assert __debug__
    units()
    second_exchange()
    triples()
    realizations()
    print("PASS")
