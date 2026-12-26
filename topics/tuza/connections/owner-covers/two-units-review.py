"""Exhaustive local packing tests for the two-demand exchange.

No graph-realizability assumptions beyond the stated local constraints.
The optional --impact mode experiments on uniform-check.py in memory.
"""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

assert __debug__


def edge(i,j):
    return frozenset((i,j))


def local(n):
    vertices=range(n)
    all_edges=set(map(frozenset,combinations(vertices,2)))
    faces=[set(map(frozenset,combinations(tri,2)))
           for tri in combinations(vertices,3)]
    packs=[set.union(*choice) for choice in combinations(faces,n-3)
           if len(set.union(*choice))==3*(n-3)]
    assert len(packs)=={4:4,5:15}[n]
    counts=Counter()
    for old in packs:
        unused=all_edges-old
        for prescribed in old:
            choices=[pack for pack in packs if prescribed not in pack]
            if n==5:
                def appropriate(new):
                    new_edges=new-old
                    if len(new_edges)!=2:
                        return False
                    center,= [w for w in vertices if all(w not in e for e in unused)]
                    if center in prescribed:
                        return len(set().union(*new_edges))==3
                    return len(set().union(*new_edges))==4
                assert any(appropriate(a) and appropriate(b)
                           and ((a-old)|(b-old))==unused for a,b in combinations(choices,2))
                counts['complementary changes']+=1
            for f in unused:
                blocked=not any(f not in p for p in choices)
                assert blocked == (n==4 and not(f&prescribed))
                counts['single conflict']+=1
        # Rooted sources B_r and E. First choose arbitrary w,r,k.
        # The corresponding E variables are w,b,e.
        for w,r,k in permutations(vertices,3):
            rk,wr,wk=edge(r,k),edge(w,r),edge(w,k)
            if wr in unused and rk in old:
                def deg2(pack):
                    return sum(w in f for f in pack)==2
                assert any(rk not in p and wr not in p and wk in p
                           and deg2(p) and len(p-old)==2 for p in packs)
                counts['rooted B_r']+=1
                assert any(rk not in p and deg2(p) and wr in p for p in packs)
                counts['rooted E']+=1
            if wr in unused and rk in unused:
                at_w=[f for f in old if w in f]
                assert wk in at_w and len(at_w)==2
                counts['absent B_r intersecting root conflict']+=1
        for w in vertices:
            at_w={e for e in old if w in e}
            for x,y in combinations(unused,2):
                root_hits=int(w in x)+int(w in y)
                forced=set.intersection(*(p for p in packs if x not in p and y not in p))
                lost=at_w&forced
                if not(x&y):
                    assert n==5
                    if root_hits==1:
                        assert len(at_w)==2 and len(lost)==1
                        assert all(not(u&f) or (u&f)=={w} for u in unused for f in lost)
                        counts['disjoint root and remote']+=1
                    else:
                        assert root_hits==0 and len(lost)==4
                        counts['two disjoint remote']+=1
                elif n==5 and root_hits==1:
                    assert len(lost)<=1
                    counts['meeting conflicts in K5']+=1
            if n==4:
                for req in at_w:
                    v,=req-{w}
                    remote={e for e in unused if w not in e}
                    avoid={e for e in remote if v in e}
                    assert len(avoid)==1
                    assert any(not p.intersection(avoid|{req}) for p in packs)
                    counts['remote side conflict']+=1
        counts['packings']+=1
    print('K'+str(n),dict(sorted(counts.items())))


def impact():
    # The degree bound alone allows all preferred owners to have two demands.
    # Change only the degree. Keep every other rule in the supplied checker.
    src=Path(__file__).with_name('uniform-check.py').read_text()
    key='d = 1 if h == 3 else 2'
    assert src.count(key)==1
    ctx={'__name__':'test'}
    exec(src.replace(key,'d = 2'),ctx)
    for j in range(4):
        data=[(value,face) for face,value in ctx['rows'](3,j)]
        value,face=min(data)
        print('h=3 j='+str(j),'negative',sum(v<0 for v,_ in data),'of',len(data),
              'minimum',value,'at',face)


if __name__=='__main__':
    for n in (4,5):
        local(n)
    if '--impact' in sys.argv:
        impact()
