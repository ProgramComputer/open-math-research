from itertools import combinations
from random import Random
rng=Random(456)
def subs(L):
    return [frozenset(e for i,e in enumerate(sorted(L)) if m>>i&1) for m in range(1<<len(L))]
def construct(L,a,b,h):
    E=set(L)
    nxt=4
    def new(count):
        nonlocal nxt
        nxt+=count
        return list(range(nxt-count,nxt))
    def attach(u,v):
        assert u!=v
        E.add(tuple(sorted((u,v))))
    def chain(seq):
        for i,u in enumerate(seq):
            for v in seq[i+1:i+3]:
                attach(u,v)
    def wheel(center,t,spare):
        ring=new(5) if spare else [t]+new(4)
        for i,v in enumerate(ring):
            attach(v,ring[i-1])
            attach(center,v)
        if spare:attach(ring[0],t)
    # Cover objective
    (z,)=new(1)
    spokes={}
    for e in sorted(L):
        v,u=e
        p,q,r,y=new(4)
        spokes[e]=y
        chain([u,v,p,q,r,z,y])
        wheel(p,u,True)
    legal=[x for x in subs(L) if not any(all(e in L-x for e in combinations(t,2)) for t in combinations(range(4),3))]
    H=max(len(x)-a[x] for x in legal)+h
    sets={x:new(H-len(x)+a[x]) for x in legal}
    links=[(v,spokes[e]) for x in legal for v in sets[x] for e in L-x]
    for x,y in combinations(legal,2):
        links.extend((v,w) for v in sets[x] for w in sets[y])
    for R in sets.values():
        for v in R:attach(z,v)
    for u,v in links:
        d,f=new(2)
        attach(u,d)
        attach(d,f)
        attach(f,v)
        attach(z,d)
        attach(z,f)
    # Packing objective
    who={e:i for i,e in enumerate(sorted(L))}
    gids={i:e for e,i in who.items()}
    current=len(who)
    label={}
    for X in subs(L):
        for j in range(h+len(X)-b[X]):
            label[current]=X
            current+=1
    graph=[(x,y) for x,y in combinations(range(current),2) if
           (x in gids and y not in gids and gids[x] in label[y]) or
           (x not in gids and label[x]!=label[y])]
    degree=[0]*current
    for u,v in graph:
        degree[u]+=1;degree[v]+=1
    paths=[]
    replace=[]
    for i,d in enumerate(degree):
        path=[(i,j) for j in range(2*d+1)]
        paths.append(path)
        replace.extend(zip(path,path[1:]))
    free=[path[2::2] for path in paths]
    rng.shuffle(graph)
    for i,j in graph:
        replace.append((free[i].pop(),free[j].pop()))
    sides={}
    for path in paths:
        for s in path:
            x,y=s
            if x in gids and y==0:
                u,v=gids[x];(w,)=new(1)
                wheel(w,v,False)
                sides[s]=[(u,w)]
            else:
                u,v,w=new(3)
                sides[s]=[(u,v),(v,w),(w,u)]
                rng.shuffle(sides[s])
            chain([u,v,w])
    rng.shuffle(replace)
    for x,y in replace:
        a1,b1=sides[x].pop()
        c1,d1=sides[y].pop()
        chain([b1,a1,*new(4),d1,c1])
    assert all((i,j) in L for i,j in E if j<4)
    return E
