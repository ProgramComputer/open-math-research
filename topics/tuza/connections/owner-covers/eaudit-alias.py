"""Direct page intersections in the equal-tip exchange.

The finite model imposes necessary separations, without requiring a whole
graph or the existence of all auxiliary units. It tests possible aliases of
the terminal pair and virtual owners against the collision accounting.
"""
from collections import Counter
from itertools import combinations, product


def edge(a, b):
    assert a != b
    return ''.join(sorted((a, b)))


def clique(vertices):
    return {edge(a, b) for a, b in combinations(vertices, 2)}


def extensions(vertices, names):
    if not names:
        yield ()
        return
    for a in vertices + names[0]:
        for tail in extensions(vertices if a in vertices else vertices + a, names[1:]):
            yield (a, *tail)


def check(e, virtual, other, w, z, h, l, counts):
    owners = [('ijx', 't'), ('rby', 't'), ('idf', 'v'), ('r'+e+'g', 'k')]
    if virtual:
        owners.append(('jd'+w, z))
    if other:
        owners.append(('b'+e+h, l))
    units = ('xytp', 'fvyp', 'gkxp')
    R = set().union(*(clique(group) for group in units))
    if not virtual:
        R.add('dj')
    if not other:
        R.add(edge('b', e))
    occupied = set()
    for triangle, tip in owners:
        if len(set(triangle + tip)) < 4:
            return
        faces = clique(triangle)
        if not occupied.isdisjoint(faces):
            return
        occupied |= faces
        R |= {edge(a, tip) for a in triangle}
    if R & occupied or 'dx' in R or edge(e, 'y') in R:
        return
    # Residual common neighbors are unique at each owner edge.
    neighbors = {}
    for a, b in R:
        neighbors.setdefault(a, set()).add(b)
        neighbors.setdefault(b, set()).add(a)
    for triangle, tip in owners:
        for a, b in combinations(triangle, 2):
            if neighbors[a] & neighbors[b] != {tip}:
                return
    if virtual and (w in 'xytpfv' or z in 'xytpfv' or
                    neighbors[w] & set('ijxtdfv') or neighbors[z] & set('ixf')):
        return
    if other and (h in 'xytpgk' or l in 'xytpgk' or
                  neighbors[h] & set('rbyt'+e+'gk') or neighbors[l] & set('ryg')):
        return

    counts['diagrams'] += 1
    if e == 'd':
        counts['equal third terminals'] += 1
    if virtual and other:
        counts['two virtual owners'] += 1
        if set(w+z) & set(h+l):
            counts['auxiliary or tip alias'] += 1

    for alpha, gamma, beta in product('ij', 'br', ('r', e)):
        rooted = other and l in 'ij'
        if rooted and (gamma != 'b' or alpha == l or beta != 'r'):
            continue
        if other and not rooted and gamma == 'b':
            continue
        if beta == e and (virtual or gamma != 'r'):
            continue
        base = ['ijd', alpha+'xt', 'ifv', 'rb'+e, gamma+'yt', beta+'gk']
        used = set().union(*(clique(t) for t in base))
        assert len(used) == 18
        for part, alt in product(('j', 'd') if virtual else ('',),
                                 ('b',) if rooted else (('b', e) if other else ('',))):
            D = clique(part+w+z) if virtual else set()
            E = clique(alt+h+l) if other else set()
            # Each virtual page uses just one extra owner edge.
            assert not (occupied & ((D & E) | (D & used) | (E & used)))
            assert len(used & occupied) == 8 + virtual + other
            assert len(occupied & D) == virtual and len(occupied & E) == other
            counts['page layouts'] += 1
            if rooted:
                counts['rooted virtual E'] += 1
                allowed = {edge(l, h)} & {'dj', 'iv'}
                assert used & E <= allowed
                if E & used:
                    counts['direct loss'] += 1
            else:
                assert not used & E
            if virtual:
                required = {edge(w, z)}
                if part == 'd':
                    required.add(edge('d', z))
                if rooted:
                    assert E & D <= ({edge('j', z)} if part == 'j' else set())
                    if E & D:
                        counts['switch needed'] += 1
                else:
                    assert E & D <= required
                # Only the ordinary comparison connector could coincide
                # with the D page among the six prescribed triangles.
                assert D & used <= (set() if other else {edge('b', e)} & required)
                if not rooted and D & (used | E):
                    counts['possible protection collision'] += 1


def run():
    counts = Counter()
    for e, virtual, other in product('de', (False, True), (False, True)):
        core = 'ijxtyrbpdfvgk' + ('' if e == 'd' else e)
        names = ('wz' if virtual else '') + ('hl' if other else '')
        for roles in extensions(core, names):
            w, z, h, l = (dict(zip(names, roles)).get(u, '') for u in 'wzhl')
            check(e, virtual, other, w, z, h, l, counts)
    print(dict(sorted(counts.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    run()
