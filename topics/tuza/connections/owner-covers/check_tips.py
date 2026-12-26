"""Exhaust the small clique packing options and the numerical discard bounds."""
from itertools import combinations, permutations, product
from math import comb


def edges(vertices):
    return frozenset(frozenset(e) for e in combinations(vertices, 2))


def local(n):
    vs = range(n)
    pairs = edges(vs)
    faces = [edges(t) for t in combinations(vs, 3)]
    packs = (faces if n == 4 else
             [a | b for a, b in combinations(faces, 2) if a.isdisjoint(b)])
    assert len(set(packs)) == (4 if n == 4 else 15)
    source_tests = star_tests = 0
    for old, new, root in product(packs, packs, vs):
        assert sum(root in e for e in new - old) <= 2
        source_tests += 1
    for b, s, t in permutations(vs, 3):
        bs, st = edges((b, s)), edges((s, t))
        assert any(P.isdisjoint(bs | st) for P in packs)
        for q in set(vs) - {b, s, t}:
            bq = edges((b, q))
            for old in packs:
                if not bs <= old or not old.isdisjoint(st | bq):
                    continue
                assert n == 5
                center, = set(vs) - {b, s, t, q}
                new = edges((center, b, t)) | edges((center, s, q))
                assert new in packs and new.isdisjoint(bs | bq | st)
                star_tests += 1
    print("Clique, packings, source tests, disjoint conflicts",
          (n, len(packs), source_tests, star_tests))
    assert (source_tests, star_tests) == {4: (64, 0), 5: (1125, 120)}[n]


def bounds():
    def limit(d, b, c):
        return 2*d - b - c + 2*comb(b, 2) + 2*comb(c, 2)
    main = [limit(d, b, c) for d, b, c in product(range(5), range(3), range(3))
            if b+c <= d]
    assert max(main) == 8
    assert limit(3, 3, 0) - 2 == 7  # common vertex outside the new base
    assert limit(3, 3, 0) - 3 == 6  # two single-edge sources
    print("Maximum discard charges", (max(main), 7, 6))


def example(size):
    # v=0, b=1, c=2. Each unit has two fresh vertices.
    G = set(edges((0, 1, 2)))
    P = set(G)
    pages = {(0, 1, 2)}
    local_triangles = set()
    for j in range(size):
        tip = 3+5*j
        pages.add((1, 2, tip))
        for root in (1, 2):
            a = tip+2*root-1
            U = (root, tip, a, a+1)
            assert G.isdisjoint(edges(U))
            G.update(edges(U))
            P.update(edges(U[:3]))
            local_triangles.update(combinations(U, 3))
    triangles = {t for t in combinations(range(3+5*size), 3) if edges(t) <= G}
    assert triangles == local_triangles | pages
    assert all(edges(t) <= P for t in pages)
    # At most one face in each K4, and at most one of the pages.
    assert len(P) == 3*(2*size+1)
    print("Tips, all triangles, packing size", (size, len(triangles), len(P)//3))


if __name__ == "__main__":
    local(4)
    local(5)
    bounds()
    example(9)
