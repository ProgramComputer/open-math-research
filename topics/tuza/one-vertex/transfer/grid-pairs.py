"""Independent row-pair check of grid.md. Python standard library, assertions enabled."""
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache


def edge(a,b):
    return tuple(sorted((a,b)))


def triangle(a,b,c):
    return frozenset(combinations(sorted((a,b,c)),2))


def faces(graph):
    vertices = set().union(*graph)
    return {f for a,b,c in combinations(vertices,3) if (f:=triangle(a,b,c)) <= graph}


def rank(collection):
    fs = list(collection)
    @lru_cache(None)
    def independent(live):
        if not live:
            return 0
        i = live[0]
        return max(independent(live[1:]),
                   1+independent(tuple(j for j in live[1:] if not (fs[i]&fs[j]))))
    return independent(tuple(range(len(fs))))


def run(u,v):
    assert u and v and u != v
    R = range(4)
    a = ["a"+str(i) for i in R]
    b = ["b"+str(i) for i in R]
    c = ["c"+str(i) for i in R]
    P = ["R"+str(i) for i in R]
    Q = ["S"+str(i) for i in R]
    T = ["T"+str(min(i,i^u)) for i in R]
    W = ["W"+str(min(i,i^v)) for i in R]
    V = ["V"+str(i) for i in R]
    H = set(a+b+c)
    bases,owners,packed,extra,matching = set(),set(),set(),set(),set()
    native = {}
    for i in R:
        for r,s,t in [(a[i],b[i],P[i]),(a[i],c[i],Q[i]),(a[i],b[i^u],T[i]),
                      (a[i],b[i^u^v],W[i]),(a[i],b[i^v],V[i^u])]:
            tri=triangle(r,s,t)
            assert not tri&packed
            packed.update(tri)
            owners.add(tri)
            bases.add(edge(r,s))
            native[edge(r,s)]=t
        extra.update((edge(P[i],Q[i]),edge(a[i],V[i])))
    for y in set(T+W):
        z = "Z"+y
        matching.add(edge(y,z))
        neighbors = [x for x in b if edge(x,y) in packed]
        assert len(neighbors) == 2
        extra.update(edge(x,z) for x in neighbors)
    F = packed|extra|matching
    X = {edge("x",w) for w in H}
    K = (F-matching)|X
    G = F|X
    old,kappa,full = map(faces,(F,K,G))
    assert owners<=old and owners<=kappa and len(owners)==20
    oldparts = [set() for _ in range(4)]
    # Old triangles divided by the type of their exterior vertices.
    for f in old:
        exterior = set().union(*f)-H
        typ = {vertex[0] for vertex in exterior}
        if typ<={"R","S"}: section=0
        elif "T" in typ: section=1
        elif "W" in typ: section=2
        else:
            assert typ=={"V"}
            section=3
        oldparts[section].add(f)
    assert [rank(fs) for fs in oldparts] == [8,4,4,4]
    rows = [set() for _ in R]
    for f in kappa:
        row = set().union(*f)&set(a)
        assert len(row)==1
        rows[a.index(row.pop())].add(f)
    # Drop all interactions between the two pairs of rows. This can only
    # increase the packing number, so two local bounds of ten suffice.
    for i in R:
        j=i^u
        assert rank(rows[i]|rows[j]) == 10
        excess = [s for s in combinations(rows[i],6) if len(set().union(*s))==18]
        assert len(excess) == 1 and rank(rows[i])==6
        used=set().union(*excess[0])
        assert rank({f for f in rows[j] if not (f&used)})==4
    # Derive the signed obstruction from actual edges at the shared tips.
    flow=Counter()
    switches={edge(a[i],col) for i in R for col in (b[i],c[i])}
    switches|={edge(a[i],b[i^u]) for i in (0,u^v)}
    for y in set(T+W):
        diagonal = {e for e,t in native.items() if t==y}
        assert len(diagonal)==2
        endpoints=set().union(*diagonal)
        cross = {e for e in bases-diagonal if set(e)<=endpoints}
        assert len(cross)==2 and all(triangle(*e,y) in old for e in cross)
        flow.update(cross)
        flow.subtract(diagonal)
        assert (diagonal & switches) or not (cross <= switches)
    assert +flow==Counter(edge(a[i],b[i]) for i in R)
    assert -flow==Counter(edge(a[i],b[i^u^v]) for i in R)
    allbases = bases|matching|{edge(P[i],Q[i]) for i in R}
    assert len(allbases)==28 and all(t&allbases for t in full)
    print(u,v,len(old),len(kappa),len(full),len(owners),len(allbases))


if __name__ == "__main__":
    print("u v F-triangles K-triangles G-triangles owners all-bases")
    for u,v in permutations((1,2,3),2):
        run(u,v)
