"""Independent reconstruction. Python 3.10+, assertions enabled. No solver."""
from itertools import combinations,product
from functools import lru_cache
I=range(6)
A={i:f'a{i}' for i in I}
B={i:f'b{i}' for i in I}
C={i:f'c{i}' for i in I}
heads=set(A.values())|set(B.values())|set(C.values())
E,M=set(),set()
def e(a,b):
    return tuple(sorted((a,b)))
def triangle(t):
    return frozenset(e(*s) for s in combinations(t,2))
def add(*vs):
    E.update(triangle(vs))
for i in I:
    add(A[i],C[i],f's{i}')
    add(A[i],B[i^1],f'r{i}')
    add(f's{i}',f'r{i}')
for i,j in combinations(I,2):
    if i%2!=j%2 and i^1!=j:
        continue
    tip=f'p{i}{j}'
    leaf=f'w{i}{j}'
    add(tip,leaf)
    M.add(e(tip,leaf))
    for u,v in [(i,j),(j,i)]:
        add(B[u],leaf)
        if u^1==v:
            add(A[u],B[u],tip)
        else:
            add(A[u],B[v],tip)
            add(A[u^1],B[v],f'z{u}{v}')
            add(A[u],f'z{u}{v}')
star={e('x',a) for a in heads}
def faces(edges):
    V=set().union(*edges)
    return [s for s in combinations(sorted(V),3) if triangle(s)<=edges]
def maxpack(f):
    # Independent set on the intersection graph, branched on largest degree.
    bits=[sum(1<<j for j,t in enumerate(f) if len(set(t)&set(s))>=2) for s in f]
    @lru_cache(None)
    def dp(U):
        if not U: return 0
        ds=[(i,(U&bits[i]).bit_count()) for i in range(len(bits)) if U>>i&1]
        v,d=max(ds,key=lambda p:p[1])
        if d==1:return len(ds)
        return max(dp(U^(1<<v)),1+dp(U&~bits[v]))
    return dp((1<<len(f))-1)
F=faces(E)
R=faces(E-M)
K=faces((E-M)|star)
G=faces(E|star)
print('old vertices, edges, match edges',len(set().union(*E)),len(E),len(M))
print('triangles F,R,K,G',*map(len,(F,R,K,G)))
# Partition F by exterior component. Each subproblem ignores conflicts across parts.
parts={}
for s in F:
    tip=next(iter(set(s)-heads))
    k='r'+tip[1:] if tip[0] in 'rs' else 'p'+tip[1:] if tip[0] in 'pw' else tip
    parts.setdefault(k,[]).append(s)
upper=sum(maxpack(part) for part in parts.values())
print('F upper',upper)
assert upper==42
def native(t):
    v,=set(t)-heads
    a,=set(t)&set(A.values())
    b,=set(t)-{v,a}
    if v[0] in 'rs':return True
    if v[0]=='z':return int(a[1:])^1==int(v[1])
    assert v[0]=='p'
    i,j=map(int,v[1:])
    return (a[1:]==b[1:])==(i^1==j)
P=[s for s in R if len(set(s)&heads)==2 and native(s)]
assert len(P)==42 and len(set().union(*(triangle(s) for s in P)))==126
assert all(len(set(t)&set(A.values()))==1 for t in K)
pairs=[[t for t in K if {A[i],A[i+1]}&set(t)] for i in range(0,6,2)]
caps=[maxpack(f) for f in pairs]
print('K pair packing numbers',caps)
assert caps==[14]*3
cover={edge for edge in E if len(set(edge)&heads)!=1}
assert len(cover)==57 and all(cover&triangle(t) for t in G)
print('all bases and exterior labels cover',len(cover))
owner={e(*sorted(set(t)&heads)): next(iter(set(t)-heads)) for t in P}
ordinary=[set(t) for t in R if len(set(t)&heads)==1]
rows=set(A.values())
packedlegs={e(u,v) for (a,b),v in owner.items() for u in (a,b)}
force={edge for edge,v in owner.items() if any({edge[0],v}<=t for t in ordinary)}
forbid={e(a,b) for a,b in owner for t in R if {a,b}<=set(t)
        for v in set(t)-heads if e(a,v) not in packedlegs}
assert (len(force),len(forbid),len(owner))==(12,12,42)
assert not force&forbid
clauses=[]
for (a,b),(i,j) in combinations(owner,2):
    if owner[a,b]!=owner[i,j]: continue
    assert (a,j) in owner and (i,b) in owner
    clauses.append(({(a,b),(i,j)},{(a,j),(i,b)}))
assert len(clauses)==9
variables=sorted(set.union(*(u|v for u,v in clauses))-force-forbid)
assert len(variables)==6
from collections import Counter
counts=Counter()
for flags in product([False,True],repeat=len(variables)):
    S=force|{v for v,t in zip(variables,flags) if t}
    counts[sum(not(u&S) and v<=S for u,v in clauses)]+=1
assert min(counts)>0
print('unsatisfied clauses and counts',sorted(counts.items()))
print('full number of switch sets excluded',sum(counts.values())*2**(len(P)-len(force)-len(forbid)-len(variables)))
