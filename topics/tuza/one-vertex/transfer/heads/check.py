"""Verify two exceptional stars directly. Run python3 -B check.py."""

from collections import defaultdict
from functools import cache
from itertools import combinations

assert __debug__


def key(s):
    return ''.join(sorted(s))


def pairs(s):
    return {''.join(t) for t in combinations(sorted(s), 2)}


def words(s):
    return {key(t) for t in s.split()}


def triples(graph):
    vertices = sorted(set(''.join(graph)))
    return {''.join(t) for t in combinations(vertices, 3) if pairs(t) <= graph}


def verify_packing(t, graph):
    assert all(pairs(v) <= graph for v in t)
    assert len(set().union(*(pairs(v) for v in t))) == 3*len(t)


def rank(graph):
    """Branch on a shared edge. Either none or one incident triangle is used."""
    t = sorted(triples(graph))
    incident = defaultdict(int)
    for j, u in enumerate(t):
        for e in pairs(u):
            incident[e] |= 1 << j
    forbidden = [0]*len(t)
    for j, u in enumerate(t):
        for e in pairs(u):
            forbidden[j] |= incident[e]
    masks = sorted(set(incident.values()))

    @cache
    def visit(bits):
        if not bits:
            return 0
        # An isolated triangle, or one conflicting with just one other,
        # belongs to some optimum by exchanging the sole competitor.
        u = bits
        while u:
            b = u & -u
            u ^= b
            j = b.bit_length()-1
            if (forbidden[j] & bits).bit_count() <= 2:
                return 1 + visit(bits & ~forbidden[j])
        group = max((bits & m for m in masks), key=int.bit_count)
        best = visit(bits ^ group)
        while group:
            b = group & -group
            j = b.bit_length()-1
            best = max(best, 1 + visit(bits & ~forbidden[j]))
            group ^= b
        return best

    result = visit((1 << len(t))-1)
    visit.cache_clear()
    return result


def matching_and_cover(edges, match, cover):
    assert match <= edges
    assert len({i for i, j in match}) == len(match) == len({j for i, j in match})
    assert all(i in cover or j in cover for i, j in edges)
    assert len(match) == len(cover)
    return len(match)


def show(items):
    return ' '.join(sorted(items)) or '-'


def run(extended):
    raw = 'abA adB acC bdD cdE buF cuG aeH dgJ egK'
    ordinary = words('AF DF CG EG BH JK')
    matching = words('AC BD EJ FG HK')
    if extended:
        raw += ' akP dfP etP ikQ ijR bhL alL dmL hnM noN cpT aqT drT psU svV'
        ordinary |= words('QR MN UV')
        matching |= words('PQ RS LM NO TU VW')
    n = words(raw)
    q = len(n)
    assert q == (25 if extended else 10)
    heads = {h for h in ''.join(n) if h.islower()}
    assert 'x' not in heads
    assert not ordinary & matching and len(set(''.join(matching))) == 2*len(matching)
    assert {t[0] for t in n} <= set(''.join(matching))
    bases = {u[1:] for u in n}
    f = ordinary | matching | set().union(*map(pairs, n))
    assert len(bases) == q and len(f) == len(ordinary)+len(matching)+3*q
    spokes = {h+'x' for h in heads}
    graphs = f, f-matching, (f-matching)|spokes, f|spokes
    verify_packing(n, f-matching)
    ranks = [rank(g) for g in graphs]
    print('native', q, 'triangles', *(len(triples(g)) for g in graphs), 'packing', *ranks)
    assert ranks[:3] == [q]*3
    t = triples(f)
    old = {u for u in t if u.islower()}
    assert old == {'abd', 'acd'}
    contacts = {u for u in t if u[:2] in ordinary}
    on_m = {u for u in t if u[:2] in matching}
    assert len(contacts) == len({u[:2] for u in contacts}) == len(ordinary)
    assert len(on_m) == len({u[:2] for u in on_m})
    assert all(u[-1] in heads for u in contacts | on_m)
    legs = {v: pairs(v)-bases for v in n}
    owner = {e: v for v in n for e in legs[v]}
    active = set().union(*map(pairs, contacts))-ordinary
    assert active <= owner.keys()
    assert all(len(active & legs[v]) <= 1 for v in n)
    assert all(not pairs(u) & active for u in on_m)
    arrows = {}
    for v in n:
        r, b, d = v
        for h, j in ((b,d),(d,b)):
            ls = {s[:2] for s in contacts if r+h in pairs(s)}
            if ls:
                arrows[h,j] = ls
    exceptional = set()
    for (h,i),(j,k) in combinations(arrows,2):
        if i == k and key(h+j) in bases and len(arrows[h,i] | arrows[j,k]) >= 2:
            exceptional.add(key(h+j))
        if h == j and (arrows[h,i] & arrows[j,k]) and key(i+k) in bases:
            w, = [v for v in n if v[1:] == key(i+k)]
            assert w[0]+h not in f
    assert exceptional == {'ab','ac'}
    for v in n:
        if v[1:] in exceptional:
            assert {h for h in heads if v[0]+h in f} == set(v[1:])
    print('  exceptional', show(exceptional), 'head triangles', show(old))
    # Every ordinary label has a unique contact, so there is no support choice.
    # Designate the five core labels first, then the three delayed ones.
    alternate = t - n - old - on_m - contacts
    assert all(u[1:] in bases and u[0].isupper() for u in alternate)
    blocked, req, used = set(), set(), set()
    for s in sorted(on_m, key=lambda u: (u[:2] in words('PQ LM TU'),u)):
        assert not (pairs(s) & req) and s[:2] not in used
        used.add(s[:2])
        for e in pairs(s) - matching:
            v = owner[e]
            if not legs[v] & active:
                assert (legs[v] - {e}) & req
            blocked.add(v)
        supported = {v for v in blocked if legs[v] & active}
        row = {v: next(iter(legs[v] & active))[1] for v in supported}
        for v in supported:
            for u in alternate:
                if u[1:] == v[1:]:
                    req.add(u[0]+row[v])
    assert req <= owner.keys() and all(len(legs[v] & (req|active)) <= 1 for v in n)
    assert all(not pairs(u) & req for u in on_m)
    designated = set().union(*map(pairs, on_m)) - matching
    rem = {v: next(iter(legs[v]-designated)) for v in blocked}
    ordinary_rows = {s for s in contacts if pairs(s)-ordinary <= set(rem.values())}
    live = {s[2] for s in ordinary_rows}
    assert live == set('abcg')
    left = {v for v in supported if row[v] in live}
    targets = blocked - supported
    assert targets == (words('akP bhL cpT') if extended else set())
    B = set()
    for v in left:
        for u in targets:
            alt = u[0]+v[1:]
            if alt in alternate and rem[u] == u[0]+row[v]:
                other, = pairs(alt)-{v[1:],rem[u]}
                if other not in active:
                    B.add((v[1:],u[0]))
    assert B == ({('ad','P'),('ae','P'),('ab','L'),('bd','L'),('ac','T'),('cd','T')}
                 if extended else set())
    old_match = {('ad','P'),('ab','L'),('ac','T')} if extended else set()
    old_right = {r for l,r in old_match}
    p = matching_and_cover(B,old_match,old_right)
    reached = {v[1:] for v in left} - {l for l,r in old_match}
    while True:
        reach_r = {r for l,r in B if l in reached}
        more = {l for l,r in old_match if r in reach_r} - reached
        if not more:
            break
        reached |= more
    assert reached == {v[1:] for v in left} and reach_r == old_right
    print('  bipartite edges', show(l+'-'+r for l,r in B), 'p', p)
    # The original spoke payments use the requested idle legs in full.
    unblocked = n-blocked
    paid = set().union(*(legs[v] & (req | active) for v in unblocked))
    initial = ((bases-reached) | used | paid | {h+'x' for h in live}
               | {rem[v] for v in left | targets})
    all_tris = triples(f|spokes)

    def missed(cover):
        assert cover <= f|spokes
        return {u for u in all_tris if not pairs(u) & cover}

    assert missed(initial) == old
    assert {h+j for (h,j) in arrows if key(h+j) in set.union(*map(pairs,old))} == {
        'ad','ba','ca','bd','cd'}
    assert all(v[1:] in reached for v in left)
    # Center a. No outgoing-outgoing edge. The link edges are db and dc.
    center = {(l,r) for l,r in B if l in {'ad','ae'}}
    extra = {('ad','b'),('ad','c')}
    new_match = {('ad','b')} | ({('ae','P')} if extended else set())
    new_cover = {'ad'} | ({'P'} if extended else set())
    b1 = matching_and_cover(center|extra,new_match,new_cover)
    b0 = len({r for l,r in center})
    v = len(extra & new_match)
    assert b1 == b0+1 and v == 1
    spoke = initial|{'ad'}
    assert not missed(spoke)
    # Free ab,bd in row b by dropping its pair. Keep the c pair and ae-P.
    comp = {('ae','P'),('ac','T')} if extended else set()
    assert comp <= B and not {l for l,r in comp} & pairs('abd')
    assert len(comp) >= p-b0+b1-2*v
    assert len(spoke)-len(initial)+p-len(comp) <= 2*v
    if extended:
        assert B & {(l,'L') for l in pairs('abd')} == {('ab','L'),('bd','L')}
    disp, add = set(), set()
    for l,r in comp:
        alt = r+l
        other, = pairs(alt)-{l,rem[next(u for u in targets if u[0] == r)]}
        disp.add(owner[other])
        add.add(alt)
    assert disp <= unblocked and len(disp) == len(comp)
    assert not any(legs[u] & active for u in disp)
    row_match = words('aBH bAF cCG gJK')
    row_cover = words('aB bF cG gJ')
    assert row_match <= ordinary_rows and len(row_match) == len(row_cover)
    assert all(pairs(u) & row_cover for u in ordinary_rows)
    pack = on_m | (unblocked-disp) | add | row_match | {'abd'}
    verify_packing(pack,f)
    assert len(pack) == q-len(blocked)+len(used)+len(row_match)+1
    base = bases | used | row_cover | set().union(*(legs[u] & active for u in unblocked-disp))
    assert not missed(base) and len(spoke)+len(base) <= 4*q
    print('  center a, old and new sizes', b0, b1, 'new pairs', v, 'comparison pairs',
          len(comp), 'comparison packing', len(pack))
    print('  initial, repaired and base cover costs',len(initial),len(spoke),len(base))
    if extended:
        # Center d. Both bad link edges run into a. Check Lemma 3 and the switch.
        assert req == words('aP bL cT aL aT')
        assert 'La' in paid and owner['La'] == 'Lal' and not legs['Lal'] & active
        assert rem['Lbh'] == 'Lb' and 'LM' in used
        assert {l for l,r in B if r == 'L'} == {'ab','bd'}
        assert {l for l,r in B if r == 'T'} == {'ac','cd'}
        assert {l for l,r in B if r == 'P'} == {'ad','ae'}
        # Keep a-row bases, cover its sole old contact, omit idle payment aL.
        switched = (initial - words('ax aB aH aP aL')) | words('ad ae aB')
        assert not missed(switched) and len(switched) <= len(initial)
        print('  sink d, restored a-row, removed idle payment aL, cost',len(switched))


if __name__ == '__main__':
    run(False)
    run(True)
