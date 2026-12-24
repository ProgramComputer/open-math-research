"""Independent integer audit of a finite instance of R. No packages required."""
from itertools import combinations
from functools import cache
V=range(18)
E={}
def add(i,j,c,w):
    assert 0<=i<j<18 and (i,j) not in E
    E[i,j]=(c,w)
for b in range(4):
    for i in range(4):
        a,z=sorted((4*b+i,4*b+(i+1)%4))
        add(a,z,2*b+i%2,1)
for k in (0,8):
    for i,j in enumerate((0,2,1,3)):
        add(k+i,k+4+j,8,0)
add(16,17,8,2)
assert len(E)==25 and all(w>=0 for c,w in E.values())
for v in V:
    row=[E[p] for p in E if v in p]
    assert len(set(c for c,w in row))==len(row) and sum(w for c,w in row)==2
for c in range(9):
    assert sum(w for d,w in E.values() if c==d)==2
assert not any((a,b) in E and (b,c) in E and (a,c) in E for a,b,c in combinations(V,3))
@cache
def cover(es):
    if not es:return ()
    return min(((i,)+cover(tuple(p for p in es if i not in p)) for i in es[0]),key=len)
@cache
def packing(es):
    if not es:return ()
    p=es[0]
    return max(packing(es[1:]),(p,)+packing(tuple(q for q in es if
        set(p).isdisjoint(q) and E[p][0]!=E[q][0])),key=len)
if __name__=='__main__':
    C,M=cover(tuple(E)),packing(tuple(E))
    assert (len(C),len(M))==(11,5)
    print('vertices',len(V),'edges',len(E),'cover',C,'rainbow matching',M)
