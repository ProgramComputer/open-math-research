"""Exact checks of the cut, individual units, and one-page boundary examples."""
from collections import Counter
from itertools import combinations, product
from interactions import clique, packings, triples

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def unit_tests():
    for n in (4,5):
        names = 'abcde'[:n]
        C = clique(names)
        family = packings(names)
        count = Counter()
        assert len(family) == {4:4, 5:15}[n]
        for old in family:
            unused = C-old
            for x,y in combinations(unused,2):
                if set(x)&set(y):
                    assert ''.join(sorted(set(x)^set(y))) in old
                    count['unused wedges'] += 1
            for e,f in combinations(C,2):
                if n==5 or set(e)&set(f):
                    assert any(not ({e,f}&P) for P in family)
                    count['two avoidances'] += 1
            for req,other in product(old,unused):
                forced = all(other in P for P in family if req not in P)
                assert forced == (n==4 and not set(req)&set(other))
                count['opposition'] += 1
        print('K'+str(n),dict(sorted(count.items())))


def cuts():
    checked = 0
    # L = released unless uncut, C = core buys all uncut, M = one-mark
    # occurrence necessarily marked by Lemma 3, hence purchased outright.
    for roles in product('LCM',repeat=3):
        if roles.count('L') not in (1,3):
            continue
        for bits in product((0,1), repeat=3):
            bought = [r == 'M' or bits[i] == bits[(i+1)%3] for i,r in enumerate(roles)]
            assert any(bought)
            checked += 1
    print('Three-edge role and bit assignments',checked)
    # On any simple graph, fixing one leg across the cut does not alter
    # the marginal on another leg. Enumerate the two overlap shapes.
    for second in ((0,2),(2,3)):
        assignments = [bits for bits in product((0,1),repeat=4) if bits[0] != bits[1]]
        assert 2*sum(bits[second[0]]==bits[second[1]] for bits in assignments) == len(assignments)
    # Check all possible orientations of a triple of legs. The fourth
    # through sixth vertices complete three edge-disjoint owners.
    for orientations in product((0,1),repeat=3):
        bases,legs = set(),set()
        for i,flip in enumerate(orientations):
            a,b = i,(i+1)%3
            if flip:
                a,b = b,a
            bases.add((b,i+3))
            legs.update(((a,b),(a,i+3)))
        total = 0
        for bits in product((0,1),repeat=6):
            bought = bases | {(x,y) for x,y in legs if bits[x]==bits[y]}
            assert any(x<3 and y<3 for x,y in bought)
            total += len(bought)
        assert total == 6*2**6
    print('Leg overlap shapes 2, oriented triples and bit assignments',8*2**6)


def reconstruct(name, owners, cliques, extras, expected, pair):
    """Rebuild the graph, verify the packing and recover all units and pages."""
    vertices = ''.join(sorted(set(''.join(owners + cliques + extras))))
    E = set().union(*(clique(q) for q in owners+cliques+extras))
    packed = set().union(*(clique(q) for q in owners))
    assert len(packed) == 3*len(owners)
    unused = E-packed
    triangles = [T for T in triples(vertices) if T<=E]
    # Exhaustive search at cardinality one higher suffices.
    assert not any(len(set().union(*sub)) == 3*len(sub)
                   for sub in combinations(triangles,len(owners)+1))
    tau = next(j for j in range(len(E)+1)
               if any(all(T&set(choice) for T in triangles) for choice in combinations(E,j)))
    units = []
    for n in (4,5):
        for group in combinations(vertices,n):
            C = clique(''.join(group))
            if C<=E and len(C&unused)==n-1 and sum(clique(q)<=C for q in owners)==n-3:
                units.append(C)
    exceptional = [q for q in owners if all(not clique(q)<=C for C in units)]
    assert exceptional == list(expected)
    R = E-set().union(*(clique(q) for q in exceptional))
    for owner in exceptional:
        pages = [(T&clique(owner), T-clique(owner)) for T in triangles
                 if len(T&clique(owner))==1 and (T-clique(owner))<=R]
        active = set().union(*(base for base,sides in pages))
        ordinary = [sides for base,sides in pages if sides<=unused]
        assert (len(active),len(ordinary)) == expected[owner]
        assert len(pages) == len(active)
    P = clique(pair)
    assert P in triangles and len(P&R)==1 and P&R<=unused
    assert all(len(P&clique(q))==1 for q in exceptional)
    assert tau <= 2*len(owners)
    print(name, 'triangles',len(triangles),'units',len(units),'packing',len(owners),'cover',tau)


if __name__ == '__main__':
    unit_tests()
    cuts()
    reconstruct('Two type 2', ['vbc','wbd'], [], ['vw','bs','cs','ds'],
                {'vbc':(1,1),'wbd':(1,1)},'vbw')
    reconstruct('Type 2 and type 3', ['vbc','vaf','ftp','vtr'],
                ['ftpq','vtrs'], ['ab','ac','at'],
                {'vbc':(1,1),'vaf':(3,0)},'vab')
