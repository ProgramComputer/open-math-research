"""Independent finite optimization checks for joint.md. Python 3.10+, no dependencies."""
from itertools import combinations, count, product
from collections import defaultdict
from heapq import heappush, heappop

def subsets(L):
    for i in range(len(L)+1):
        for X in combinations(sorted(L),i):
            yield frozenset(X)

def make(L,a,b,h=1):
    # First construct the ordinary selector for packing.
    Q={e:set() for e in L}
    classes=[]
    def link(x,y):
        Q[x].add(y)
        Q[y].add(x)
    for Y in subsets(L):
        R=[(Y,i) for i in range(h+len(Y)-b[Y])]
        for x in R:
            Q[x]=set()
            for y in classes+list(Y): link(x,y)
        classes+=R
    # Track the two choices of objective only via the materialized graph.
    E=set(L)
    ns=count(4)
    def new(): return next(ns)
    def edge(i,j):
        e=min(i,j),max(i,j)
        assert e[0]!=e[1]
        E.add(e)
        return e
    def square(path):
        for shift in [1,2]:
            for u,v in zip(path,path[shift:]): edge(u,v)
    def cone(z,y,leaf):
        rim=[new() for _ in range(4)]+([new()] if leaf else [y])
        for u,v in zip(rim,rim[1:]+rim[:1]):
            edge(z,u)
            edge(u,v)
        if leaf: edge(y,rim[0])
    def connect(s,t):
        square([*s,new(),new(),new(),new(),*t])
    # Simultaneously make the replacement paths and realize their vertices.
    ports={}
    for x,neighbors in Q.items():
        tail=None
        needs=list(neighbors)
        for i in range(2*len(needs)+1):
            if i==0 and x in L:
                u,v=x
                w=new()
                cone(*edge(u,w),False)
                tail=edge(v,w)
            else:
                u,v,w=new(),new(),new()
                sides=[edge(u,v),edge(u,w),edge(v,w)]
                if tail is not None: connect(tail,sides[0])
                tail=sides[1]
                if i and i%2==0:
                    y=needs[i//2-1]
                    if (y,x) in ports: connect(ports.pop((y,x)),sides[2])
                    else:ports[(x,y)]=sides[2]
    assert not ports
    # Cover selector and its decoupling cones.
    z=new()
    ends={}
    for e in L:
        u,v=e
        p,q,r,y=new(),new(),new(),new()
        ends[e]=y
        square([u,v,p,q,r,z,y])
        cone(u,p,True)
    f={Y:len(Y)-a[Y] for Y in a if not triangles(L-Y)}
    classes=[]
    for Y in f:
        R=[new() for _ in range(h+max(f.values())-f[Y])]
        for x in R:
            edge(z,x)
            for y in classes+[ends[e] for e in L-Y]:
                i,j=new(),new()
                edge(i,j)
                edge(i,x)
                edge(j,y)
                edge(i,z)
                edge(j,z)
        classes+=R
    assert {e for e in E if e[1]<4}==L
    return E

def triangles(E):
    N=defaultdict(set)
    for i,j in E: N[i].add(j)
    return [(e,(i,k),(j,k)) for e in sorted(E) for i,j in [e] for k in N[i]&N[j]]

def solve(tris,pack):
    # Unit costs for purchases, or unit profits for triangles. Eliminate Boolean
    # variables by min-sum with a dynamic least-degree ordering.
    big=10**6
    facts={}
    idx=count()
    occurs=defaultdict(set)
    adj=defaultdict(set)
    def insert(keys,values):
        i=next(idx)
        facts[i]=(keys,values)
        for x in keys:
            occurs[x].add(i)
            adj[x].update(set(keys)-{x})
    if pack:
        edges=defaultdict(list)
        for i,T in enumerate(tris):
            insert((i,),(0,-1))
            for e in T:edges[e].append(i)
        for items in edges.values():
            for pair in combinations(items,2):
                insert(pair,(0,0,0,big))
    else:
        for T in tris:insert(T,(big,0,0,0,0,0,0,0))
        for e in occurs:insert((e,),(0,1))
    heap=[]
    for x in occurs:heappush(heap,(len(adj[x]),x))
    total=0
    while heap:
        d,v=heappop(heap)
        if v not in occurs or len(adj[v])!=d:continue
        assert d<18,d
        other=tuple(adj.pop(v))
        pos={x:i for i,x in enumerate((v,)+other)}
        scores=[0]*(2<<d)
        for j in occurs.pop(v):
            keys,vals=facts.pop(j)
            shifts=[pos[x] for x in keys]
            for x in keys:
                if x!=v:occurs[x].remove(j)
            for m in range(2<<d):
                key=0
                for k,l in enumerate(shifts):key|=((m>>l)&1)<<k
                scores[m]+=vals[key]
        best=list(map(min,scores[::2],scores[1::2]))
        if not other:total+=best[0]
        else:insert(other,best)
        for x in other:
            adj[x].remove(v)
            heappush(heap,(len(adj[x]),x))
    assert not facts
    return -total if pack else total

def profiles(L):
    levels=list(subsets(L))
    f={levels[0]:0}
    def rec(i):
        if i==len(levels):
            yield f.copy()
        else:
            Y=levels[i]
            lows=[f[Y-{e}] for e in Y]
            for n in range(max(lows),min(lows)+2):
                f[Y]=n
                yield from rec(i+1)
    yield from rec(1)

def instances():
    for L in [( (0,1), ), ((0,1),(0,2)), ((0,1),(2,3))]:
        L=frozenset(L)
        for a,b in product(profiles(L),repeat=2):
            yield L,a,b,int(len(L)==1)
    # Also exercise a triangular boundary with a reduced auxiliary selector.
    # Setting h=0 for these tests permits empty classes. An independent set
    # omitting all classes realizes the corresponding candidate when Y=X
    # has zero class size.
    L=frozenset(combinations(range(3),2))
    for q in [1,2]:
        a={Y:len(Y) for Y in subsets(L)}
        b={Y:min(len(Y),4-q) for Y in subsets(L)}
        yield L,a,b,0

if __name__=='__main__':
    traces=0
    for i,(L,a,b,h) in enumerate(instances(),1):
        E=make(L,a,b,h)
        for X in subsets(L):
            tris=triangles(E-X)
            t,p=solve(tris,False),solve(tris,True)
            if not X: t0,p0=t,p
            assert (t0-t,p0-p)==(a[X],b[X]),(L,X,a,b,t0-t,p0-p)
            traces+=1
        print('passed',i,'graphs,',traces,'traces, latest graph has',len(E),'edges',flush=True)
