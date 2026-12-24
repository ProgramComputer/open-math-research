"""Local certificates. Python 3.10+, run with assertions enabled."""
from itertools import combinations
from functools import lru_cache

E = frozenset((x, y) for x, y in combinations(range(13), 2)
              if (x-y) % 13 in {1, 5, 8, 12})


def edge(x, y):
    return tuple(sorted((x, y)))


def matching_cover(R, A, C):
    assert R <= E and A <= E and R.isdisjoint(A)
    assert len(set(v for e in R for v in e)) == 2*len(R) == 2*len(C)
    assert all(set(e) & C for e in E-R-A)


def images(R):
    for s in (1, 5, 8, 12):
        for t in range(13):
            f = {e: edge((s*e[0]+t) % 13, (s*e[1]+t) % 13) for e in E}
            assert set(f.values()) == E
            yield frozenset(f[x] for x in R)


def paths():
    found = set()
    for j, R, C in [
        (12, {(2,3), (4,5), (6,11), (7,8), (9,10)}, {0,2,3,6,9,10,12}),
        (5, {(2,10), (3,4), (6,7), (8,9), (11,12)}, {0,1,3,4,6,7,10}),
    ]:
        H = {(0,1), (0,j)}
        assert R <= E and len(R) == 5 and len(C) == 7
        V = {v for e in R for v in e}
        assert len(V) == 10 and {e for e in E if V.isdisjoint(e)} == H
        assert all(set(e) & C for e in E-R)
        found.update(images(H))
    assert found == {frozenset((a,b)) for a,b in combinations(E,2) if set(a)&set(b)}
    print("protected paths", len(found))


def pairs():
    e = (0,1)
    R = {(0,5), (1,9), (2,10), (3,11), (4,12), (6,7)}
    assert len(R) == 6
    matching_cover(R, {e}, {2,4,6,8,10,12})
    found = set()
    for f, S, C in [
        ((3,11), {(0,1), (2,7), (3,4), (5,6), (8,9), (10,11)}, {2,5,6,8,9,12}),
        ((6,7), {(0,1), (2,7), (3,8), (4,9), (5,10), (6,11)}, {1,3,5,8,10,12}),
    ]:
        assert e in S and f in R and len(S)==6 and S.isdisjoint(R)
        matching_cover(S, {f}, C)
        found.update(images({e, f}))
    D = {x: frozenset(y for y in E if frozenset((x,y)) in found) for x in E}

    @lru_cache(None)
    def alpha(A):
        if not A:
            return 0
        x = max(A, key=lambda t: len(D[t] & A))
        return max(alpha(A-{x}), 1+alpha(A-{x}-D[x]))

    assert all(len(N) == 3 for N in D.values()) and alpha(E) == 10
    print("mutual pairs", len(found), "independence number", alpha(E))


paths()
pairs()
