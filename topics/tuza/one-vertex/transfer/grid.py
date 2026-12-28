"""Exact rank and switch checks for grid.md. Python 3.10+, no packages."""
from itertools import combinations
from collections import defaultdict


def edge(a, b):
    assert a != b
    return frozenset((a, b))


def face(a, b, c):
    return frozenset((edge(a, b), edge(a, c), edge(b, c)))


def triangles(graph):
    vertices = sorted(set().union(*graph))
    return {f for t in combinations(vertices, 3) if (f := face(*t)) <= graph}


def check():
    old, match, heads, packed, bases = set(), set(), set(), set(), set()
    owners = defaultdict(list)
    columns = defaultdict(list)
    required, forbidden, middle, switches = set(), set(), set(), set()

    def owner(a, b, y):
        tri = face(a, b, y)
        assert not tri & packed
        packed.update(tri)
        heads.update([a, b])
        bases.add(edge(a, b))
        owners[y].append((a, b))
        columns[y].append(b)

    for i in range(4):
        a, b, c = f'a{i}', f'b{i}', f'c{i}'
        r, s, z = f'R{i}', f'S{i}', f'V{i}'
        t, h = f'T{i // 2}', f'U{i % 2}'
        mid, dest = f'b{i ^ 1}', f'b{i ^ 3}'
        owner(a, b, r)
        owner(a, c, s)
        owner(a, mid, t)
        owner(a, dest, h)
        owner(f'a{i ^ 1}', dest, z)
        old.update((edge(r, s), edge(a, z)))
        required.update((edge(a, b), edge(a, c)))
        forbidden.add(edge(a, dest))
        middle.add(edge(a, mid))
        if i in (0, 3):
            switches.add(edge(a, mid))
    switches.update(required)
    old.update(packed)
    left, right = set(), set()
    for y, pairs in owners.items():
        if len(pairs) == 1:
            continue
        assert len(pairs) == 2
        z = 'Z' + y
        match.add(edge(y, z))
        old.update(edge(z, b) for b in columns[y])
        (a, b), (d, c) = pairs
        native = {edge(a, b), edge(d, c)}
        cross = {edge(a, c), edge(d, b)}
        assert cross <= bases
        # With two native owners a directed cycle requires both cross
        # edges switched and neither native edge switched.
        assert native & switches or not cross <= switches
        if y.startswith('T'):
            assert native <= middle
            left.update(cross)
        else:
            assert cross <= middle
            right.update(native)
    assert left == {edge(f'a{i}', f'b{i}') for i in range(4)}
    assert right == forbidden and len(bases) == 20
    assert len(match) == 4 and len(set().union(*match)) == 8
    old.update(match)
    all_faces = triangles(old)
    legs = {e for e in old if len(e & heads) == 1}
    free = legs - packed
    ordinary = {f for f in all_faces if not f & (match | bases)}
    assert ordinary == {face(f'a{i}', f'R{i}', f'S{i}') for i in range(4)}
    active = set().union(*ordinary) & legs
    assert required == {edge(a, b) for y, ps in owners.items()
                        for a, b in ps if edge(a, y) in active}
    assert forbidden == {e for e in bases for f in all_faces if e in f
                         and any(v.startswith('a') for r in f & free for v in r)}
    assert not forbidden & switches
    final = old | {edge('x', a) for a in heads}
    labels = {e for e in old if not e & heads}
    assert len(bases | labels) == 28
    assert all(f & (bases | labels) for f in triangles(final))

    def no_gain(name, graph):
        faces = triangles(graph)
        contacts = sorted((f for f in faces if not f & bases), key=key)
        pages = {b: sorted((f for f in faces if b in f), key=key) for b in bases}
        assert all(len(f & bases) <= 1 for f in faces)
        # Enumerate disjoint contact choices first. A remaining triangle
        # then uses a distinct base. Choose the most constrained base next.
        def improve(count, used, todo):
            if count > 20:
                return True
            if count + len(todo) <= 20:
                return False
            choices = {b: [f for f in pages[b] if not f & used] for b in todo}
            b = min(todo, key=lambda e: (len(choices[e]), sorted(e)))
            rest = todo - {b}
            return (any(improve(count + 1, used | f, rest) for f in choices[b])
                    or improve(count, used, rest))

        tested = 0
        for size in range(1, len(contacts) + 1):
            for subset in combinations(contacts, size):
                used = set().union(*subset)
                if len(used) != 3 * size:
                    continue
                tested += 1
                assert not improve(size, used, bases)
        print(name, len(faces), tested, 'rank 20')

    def key(f):
        return sorted(set().union(*f))

    no_gain('K', final - match)
    no_gain('F', old)
    print('four swaps, acyclic switches, cover of size 28')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    check()
