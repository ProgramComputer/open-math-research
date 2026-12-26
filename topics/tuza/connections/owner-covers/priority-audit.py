"""Independent finite checks for the priority cut. Python 3.10+, assertions on."""
from functools import cache
from itertools import combinations


def subsets(s):
    for k in range(len(s) + 1):
        yield from map(frozenset, combinations(s, k))


def edges(v):
    return frozenset(''.join(p) for p in combinations(sorted(v), 2))


def opposite(v, e):
    return ''.join(sorted(set(v) - set(e)))


def covers(paid, faces):
    return all(paid & face for face in faces)


def units():
    # Canonical representatives up to renaming vertices.
    for vertices, triangles in [('abcd', ['abc']), ('abcde', ['abc', 'ade'])]:
        pack = list(map(edges, triangles))
        faces = list(map(edges, combinations(vertices, 3)))
        count = 0
        for requests in subsets(frozenset.union(*pack)):
            charges = [f for f in pack if len(f & requests) >= 2]
            budget = 2 * len(pack) + len(charges)
            if len(pack) == 1:
                # Allow every subset of requested edges to have preferred requests.
                for preferred in subsets(requests):
                    choices = []
                    if len(requests) <= 2 and preferred:
                        for p in preferred:
                            choices.append(requests | {opposite(vertices, p)})
                    elif charges:
                        choices = pack
                    else:
                        for p in requests or pack[0]:
                            choices.append({p, opposite(vertices, p)})
                    assert choices
                    for paid in choices:
                        assert requests <= paid and covers(paid, faces) and len(paid) <= budget
                        count += 1
            else:
                if len(charges) == 2:
                    choices = [frozenset.union(*pack)]
                elif charges:
                    pair = frozenset(vertices) - set(''.join(charges[0]))
                    choices = [charges[0] | edges(pair) | requests]
                else:
                    choices = []
                    for triple in combinations(vertices, 3):
                        paid = edges(triple) | edges(set(vertices) - set(triple))
                        if requests <= paid:
                            choices.append(paid)
                assert choices
                for paid in choices:
                    assert requests <= paid and covers(paid, faces) and len(paid) <= budget
                    count += 1
        print(len(vertices), 'vertices, legal choices tested', count)


def events():
    count = 0
    for n in range(9):
        # Each class specifies one of three edges and the preference bit.
        for classes in combinations(range(n+5), 5):
            counts = [j-i-1 for i, j in zip((-1, *classes), (*classes, n+5))]
            marks = [i for i, k in enumerate(counts) for _ in range(k)]
            charge = select = 0
            # A specific requesting subset has three nonrequest outcomes for
            # each remaining mark, for either fixed bit at its owner vertex.
            for size in range(n+1):
                for who in combinations(marks, size):
                    used = len({i//2 for i in who})
                    weight = 3**(n-size)
                    charge += weight * (used >= 2)
                    select += weight * (used < 3 and any(i%2 for i in who))
            a, b, c = [sum(counts[i:i+2]) for i in (0, 2, 4)]
            j, k, l = counts[1::2]
            # Unconditional charge and selection numerators at denominator 4**n.
            x, y, z = (4**i-3**i for i in (a, b, c))
            assert charge == x*y*4**c+x*z*4**b+y*z*4**a-2*x*y*z
            restored = (3**j*4**(a-j)-3**a)*(3**k*4**(b-k)-3**b)*(3**l*4**(c-l)-3**c)
            assert select == 4**n-3**(j+k+l)*4**(n-j-k-l)-x*y*z+restored
            if max(a, b, c) <= 1:
                assert 96*charge <= 5*n*4**n
                assert 16*select >= 3*(j+k+l)*4**n
            count += 1
    print('ordered arrays through eight marks', count)


def matchings():
    # A preferred request needs equality. Its unconditional probability is 1/4.
    # Check the smaller of those two union bounds against the mean matching size.
    @cache
    def maximum(graph):
        if not graph:
            return 0
        e = min(graph)
        rem = frozenset(f for f in graph if set(e).isdisjoint(f))
        return max(maximum(graph-{e}), 1+maximum(rem))

    count = 0
    vertices = 'abcdef'
    cuts = [frozenset(e for e in edges(vertices) if len(part & set(e)) == 1)
            for part in subsets(vertices[1:])]
    for graph in subsets(edges(vertices)):
        mean_sum = sum(maximum(graph & cut) for cut in cuts)
        any_equal = sum(bool(graph-cut) for cut in cuts)
        assert mean_sum >= min(any_equal, len(graph)*len(cuts)//4)
        count += 1
    print('labeled graphs of preferred edges on six vertices', count)


def test_graph(name, owners, units, connectors, expected):
    # Block notation abcT denotes an owner abc with tip T. In each four-clique
    # the first three letters form the packed face.
    blocks = owners + units
    vertices = sorted(set(''.join(blocks)))
    g = frozenset.union(*(edges(t) for t in blocks+connectors))
    t = {''.join(v): edges(v) for v in combinations(vertices, 3) if edges(v) <= g}
    pack = frozenset.union(*(edges(v[:3]) for v in blocks))
    assert len(pack) == 3*len(blocks)

    @cache
    def packing(active):
        if not active:
            return 0
        f = min(active)
        rest = frozenset(j for j in active if t[j].isdisjoint(t[f]))
        return max(packing(active-{f}), 1+packing(rest))
    assert packing(frozenset(t)) == len(blocks)
    actual = {frozenset(c) for n in (4, 5) for c in combinations(vertices, n)
              if edges(c) <= g and len(edges(c) & pack) == 3*(n-3)
              and sum(set(v[:3]) <= set(c) for v in blocks) == n-3}
    assert actual == set(map(frozenset, units))
    pos = {e: block for block in owners for e in edges(block[:3])}
    residual = g - pos.keys()
    for e, block in pos.items():
        assert [v for v in vertices if v not in e and edges(v+e)-{e} <= residual] == [block[3]]
    spoke = {e: opposite(block, e) for e, block in pos.items()}
    demands = [(f & pos.keys(), next(iter(f & residual))) for f in t.values() if len(f & pos.keys()) == 2]
    preferred = set()
    group = {}
    for block in owners:
        uses = [(next(iter(pair & edges(block[:3]))), c) for pair, c in demands if pair & edges(block[:3])]
        if not uses:
            continue
        distinct = {e for e, c in uses}
        if len(distinct) == 1:
            preferred.update(distinct)
        else:
            assert len(uses) == 2 and uses[0][1] == uses[1][1]
            group.setdefault(uses[0][1], []).append(block)
    single = {c for c in group if len(group[c]) == 1}
    big = set(group) - single
    assert (len(preferred), len(single), sum(len(group[c]) for c in big)) == expected
    label = {e: opposite(unit, spoke[e]) for unit in units for e in preferred if spoke[e] in edges(unit[:3])}
    cuts = singles = larger = bought = outside = 0
    u = sum(s not in pack for s in spoke.values())
    # Edges of exceptional owners are the only sources of random requests.
    for part in subsets(sorted(set(''.join(pos)))[1:]):
        def crosses(edge):
            return len(set(edge) & part) == 1

        paid = {e for e in pos if not crosses(e)}
        requests = {e for e in paid if not edges(pos[e][:3]) <= paid}
        needed = {spoke[e] for e in requests}
        bought += len(paid)
        outside += sum(spoke[e] not in pack for e in requests)
        paid |= needed-pack
        for unit in units:
            face = edges(unit[:3])
            ask = needed & face
            fav = {spoke[e] for e in preferred & requests} & face
            if len(ask) == 3:
                paid |= face
            else:
                chosen = min(fav or ask or face)
                paid |= ask | {chosen, opposite(unit, chosen)}
        larger += sum(not crosses(e) for e in big)
        paid |= {e for e in big if not crosses(e)}
        cross = {e for e in preferred if crosses(e)}
        assert covers(paid | cross, t.values())
        repairs = {c for pair, c in demands if c in single and all(map(crosses, pair))}
        singles += len(repairs)
        paid |= repairs
        for ell in set(label.values()):
            candidates = {e for e in cross if label[e] == ell}
            omit = max((s for s in subsets(candidates) if len(set(''.join(s))) == 2*len(s)), key=len)
            paid |= candidates-omit
        assert covers(paid, t.values())
        cuts += 1
    assert 2*bought == 3*len(owners)*cuts and 4*outside == u*cuts
    assert 8*singles == 3*len(single)*cuts and 2*larger == len(big)*cuts
    print(name, 'packing', len(blocks), 'cuts modulo complementation', cuts)


if __name__ == '__main__':
    assert __debug__
    units()
    events()
    matchings()
    test_graph('repeated', ['xabt','xcdt','yaes','ycfs'], ['xtpq','yspq'], ['be','df'], (4,0,0))
    owners = ['zabt','acds','bceu']
    blocks = ['btpq','dspq','atln','euln']
    test_graph('singleton', owners, blocks, ['zc'], (2,1,0))

    def duplicate(items):
        return items+[s.upper().replace('Z','z').replace('C','c') for s in items]
    test_graph('shared', duplicate(owners), duplicate(blocks), ['zc'], (4,0,2))
