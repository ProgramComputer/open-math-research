"""Local choices used by equal-geometry.md. Python >= 3.10, assertions on."""
from collections import Counter
from itertools import combinations, permutations

def edge(*a):
    return frozenset(a)

def check(n):
    vertices=range(n)
    edges=set(map(frozenset, combinations(vertices,2)))
    triangles=[set(map(frozenset, combinations(t,2))) for t in combinations(vertices,3)]
    packings=[set.union(*ts) for ts in combinations(triangles,n-3)
              if len(set.union(*ts)) == 3*(n-3)]
    assert len(packings)=={4:4,5:15}[n]
    counts=Counter()
    for old in packings:
        unused=edges-old
        for j,b,t in permutations(vertices,3):
            jb,bt,jt=edge(j,b),edge(b,t),edge(j,t)
            if jb not in old and bt in old:
                assert any(bt not in new and jb in new and
                           sum(j in f for f in new)==2 for new in packings)
                counts['rooted E'] += 1
            if old & {jb,bt}:
                assert any(not new & {jb,bt} and jt in new and
                           sum(j in f for f in new)==2 for new in packings)
                counts['rooted N'] += 1
            if old & {jt,bt}:
                assert any(not new & {jt,bt} and jb in new and
                           sum(j in f for f in new)==2 for new in packings)
                counts['consolidated P'] += 1
        for req in old:
            choices=[p-old for p in packings if req not in p and len(p-old)==2]
            if n==4:
                assert len(choices)==2
                (opp,)=set.intersection(*choices)
                assert not req & opp
            else:
                def standard(choice):
                    centers=set(vertices)-set.union(*(set(e) for e in unused))
                    return bool(centers & req) == (len(set.union(*(set(e) for e in choice)))==3)
                assert any(c | d == unused and standard(c) and standard(d)
                           for c,d in combinations(choices,2))
            counts['outside choices'] += 1
        for w in vertices:
            at_w={f for f in old if w in f}
            for x,y in combinations(unused,2):
                if x&y: continue
                assert n==5
                forced=set.intersection(*(p for p in packings if not p & {x,y}))
                if w in x|y:
                    assert len(at_w & forced)==1
                    counts['disjoint root and remote'] += 1
                else:
                    assert len(at_w)==4
                    counts['two remote'] += 1
    print('K'+str(n),len(packings),'packings',dict(sorted(counts.items())))

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in (4,5):
        check(n)
