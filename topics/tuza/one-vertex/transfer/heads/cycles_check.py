"""Check partner choices and replay both covers in the shared-partner example."""

from itertools import combinations, product


def edges(points):
    return {''.join(pair) for pair in combinations(sorted(points), 2)}


def graph_triangles(g):
    vs = sorted(set(''.join(g)))
    return {''.join(t) for t in combinations(vs, 3) if edges(t) <= g}


def sets_test():
    n = 0
    subsets = [set(t) for r in range(1, 5) for t in combinations('abcd', r)]
    for ps in product(subsets, repeat=3):
        if any(len(set(t)) == 3 for t in product(*ps)):
            continue
        n += 1
        assert any(ps[i] <= ps[(i+1) % 3] for i in range(3))
    print('triples of nonempty subsets', len(subsets)**3, 'without representatives', n)


def check():
    native = 'abR bcP acV adS bdT ceW bfA cgB ahC ehD fyE gyF fzI gzJ'.split()
    ordinary = set('RS PT VW AE EI BJ FJ CD'.split())
    labels = set('ST AR BP CV DW EF IJ'.split())
    g = set.union(*(edges(t) for t in native)) | ordinary | labels
    u = set(h for t in native for h in t[:2])
    bases = {t[:2] for t in native}
    owner = {t[2] + i: j for t in native for i, j in [t[:2], t[1::-1]]}
    assert len(owner) == 2*len(native)
    contacts = {t for t in graph_triangles(g) if t[:2] in ordinary}
    active = {p + t[2] for t in contacts for p in t[:2]}
    assert all(sum(t[2]+i in active for i in t[:2]) == 1 for t in native)
    rows = {t[2] for t in contacts}
    spokes = {h+'x' for h in u}
    initial = {h+'x' for h in rows} | active | labels
    missed = {t for t in graph_triangles(g | spokes) if not edges(t) & initial}
    assert missed == {'abc', 'abd'}
    partner = {}
    for i,j,p in [('a','b','R'), ('b','c','P'), ('c','a','V')]:
        assert owner[p+i] == j and p+i in active
        partner[i] = {owner[s+i] for t in contacts if t[2] == i and p in t[:2]
                      for s in t[:2] if s != p}
    assert partner == {'a':{'d'}, 'b':{'d'}, 'c':{'e'}}
    assert [i+j for i,j in ('ab','bc','ca') if partner[i] <= partner[j]] == ['ab']
    assert edges('abc') & edges('abd') == {'ab'}
    final = (initial | edges('abc')) - {'Ra'}
    base = bases | labels | set('Ra Pb Vc Ef Jg Ch'.split())
    for cover in (final,base):
        assert cover <= g | spokes
        assert all(edges(t) & cover for t in graph_triangles(g | spokes))
    assert len(final)+len(base) <= 4*len(native)
    packing = [t for t in graph_triangles(g) if t[:2] in labels] + \
              'RSa PTb VWc AEf BJg CDh abc'.split()
    assert set(packing) <= graph_triangles(g)
    assert len(set.union(*(edges(t) for t in packing))) == 3*len(packing)
    print('missed', sorted(missed), 'partners', [sorted(partner[i]) for i in 'abc'])
    print('selected abc, omitted Ra, spoke size', len(final), 'base size', len(base),
          'comparison size', len(packing))


if __name__ == '__main__':
    assert __debug__
    sets_test()
    check()
