"""Verify every supplied graph by a separate integer program and challenge further instances."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import jointcheck as jc
import highspy as hs
import numpy as np
from itertools import combinations, product
from collections import defaultdict
from math import inf
from random import Random
rng=Random(129)
def subs(L):
    return [frozenset(e for i,e in enumerate(sorted(L)) if m>>i&1) for m in range(1<<len(L))]
def triangles(E):
    adj=defaultdict(set)
    for u,v in E:adj[u].add(v);adj[v].add(u)
    return [((u,v),(u,w),(v,w)) for v in adj for u,w in combinations(sorted(adj[v]),2) if u<v<w and w in adj[u]]
def classes(L):
    S=subs(L)
    for y in product(*(range(1+len(x)) for x in S)):
        f=dict(zip(S,y))
        if all(0<=f[x]-f[x-{e}]<=1 for x in S for e in x):yield f
def admissible(L):
    monos=list(classes(L))
    S=subs(L)
    legal=[y for y in S if not triangles(L-y)]
    AA=[a for a in monos if all(a[x]==max(a[y]-len(y-x) for y in legal if x<=y) for x in S)]
    BB=[b for b in monos if all(b[x|set(T)]>b[x] for x in S for T in triangles(L-x))]
    return AA,BB
def newinstances():
    for L in [((0,1),),((0,1),(0,2)),((0,1),(2,3))]:
        L=frozenset(L)
        for a,b in product(*admissible(L)):yield (L,a,b,int(len(L)==1),0)
    L=frozenset(combinations(range(3),2))
    A,B=admissible(L)
    for m in [3,2]:yield (L,{x:len(x) for x in subs(L)},{x:min(m,len(x)) for x in subs(L)},0,0)
    print("triangle profiles",len(A),len(B),flush=True)
    for q in [1,2,3]:yield (frozenset([(0,1)]),{x:0 for x in subs([(0,1)])},{x:len(x) for x in subs([(0,1)])},0,q)
    for a,b in zip(A,[max(B,key=lambda x: sum(x.values()))]*len(A)):
        yield (L,a,b,0,0)
def boost(E,q):
    at=max(max(s) for s in E)+1
    S=[]
    def fresh(m):
        nonlocal at
        at+=m
        return list(range(at-m,at))
    def trip(A,B,C):
        for U,V in [(A,B),(B,C),(A,C)]:
            E.update(tuple(sorted((u,v))) for u in U for v in V)
    for u,v in sorted(E):
        M=fresh(q)
        trip(M,[u]+fresh(q),[v]+fresh(q))
        S+=M
    trip(S,fresh(q),fresh(q))
    adj=defaultdict(set)
    for u,v in E:adj[u].add(v);adj[v].add(u)
    assert min(len(adj[u]&adj[v]) for u,v in E)>=q
def solve(n,rows,packing):
    h=hs.Highs()
    for k,v in dict(output_flag=False,threads=1,mip_rel_gap=0,mip_abs_gap=0,time_limit=3).items():assert h.setOptionValue(k,v)==hs.HighsStatus.kOk
    assert h.addCols(n,np.full(n,-1. if packing else 1.),np.zeros(n),np.ones(n),0,[],[],[])==hs.HighsStatus.kOk
    assert h.changeColsIntegrality(n,np.arange(n),np.ones(n,dtype='uint8'))==hs.HighsStatus.kOk
    d=len(rows)
    nnz=sum(map(len,rows))
    assert h.addRows(d,np.full(d,0 if packing else 1),np.full(d,1 if packing else inf),nnz,np.cumsum([0]+list(map(len,rows))),[j for row in rows for j in row],np.ones(nnz))==hs.HighsStatus.kOk
    assert h.run()==hs.HighsStatus.kOk and h.getModelStatus()==hs.HighsModelStatus.kOptimal
    x=list(map(round,h.getSolution().col_value))
    assert all(v in [0,1] for v in x)
    assert all((sum(x[j] for j in row)<=1) if packing else (sum(x[j] for j in row)>=1) for row in rows)
    val=sum(x)
    assert abs(abs(h.getObjectiveValue())-val)<1e-4
    assert abs(abs(h.getInfo().mip_dual_bound)-val)<1e-4
    return val
def check(E):
    T=triangles(E)
    assert set(T)==set(jc.triangles(E))
    adj=defaultdict(list)
    ids={e:i for i,e in enumerate(E)}
    for i,z in enumerate(T):
        for e in z:adj[e].append(i)
    return solve(len(E),[[ids[e] for e in z] for z in T],False),solve(len(T),list(adj.values()),True)
n=0
for i,(L,a,b,h,q) in enumerate(newinstances(),1):
    E=jc.make(L,a,b,h)
    if q:boost(E,q)
    for x in subs(L):
        t,p=check(E-x)
        if not x:t0,p0=t,p
        assert (t0-t,p0-p)==(a[x],b[x]),(i,L,a,b,x,t0,t,p0,p)
        n+=1
    print(i,n,len(E),q,flush=True)
