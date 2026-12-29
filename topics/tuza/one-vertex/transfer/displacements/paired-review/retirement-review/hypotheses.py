"""Independent checks of the stated local criteria, ranks and seven-to-eight exchange."""
from collections import defaultdict,Counter
from itertools import product
from cases import *

assert __debug__

class Graph:
    def __init__(self,data):
        self.data=data
        f,m,x,h,ends,base,owner=parse(data)
        self.f,self.m,self.x,self.h,self.ends,self.base,self.owner=f,m,x,h,ends,base,owner
        self.q=len(base)
        self.tx=triangles(f|x)
        ts=triangles(f)
        self.ts=ts
        self.native={u:word(u+t) for u,t in base.items()}
        assert [rank(triangles(g)) for g in (f,f-m,(f-m)|x)]==[self.q]*3
        assert all(set(t)&h for t in ts)
        self.contacts={t for t in ts if len(set(t)&h)==1}
        oc=self.oc={t for t in self.contacts if t[:2] not in m}
        internal=self.internal={t for t in oc if set(t[:2])<=ends}
        self.labels=Counter(t[:2] for t in internal)
        self.exposed={u for u,z in base.items() if z in ends}
        self.legs={u:pairs(t)-{u} for u,t in self.native.items()}
        self.by_leg={e:u for u,legs in self.legs.items() for e in legs}
        self.touch={t:{self.by_leg[e] for e in ts[t] if e in self.by_leg} for t in self.contacts}
        assert all(self.touch.values()) and all(len(self.touch[t])==2 for t in oc)
        self.adj={u:{t for t in internal if u in self.touch[t]} for u in base}
        self.collisions={}
        self.head={u:only({t[2] for t in ne}) for u,ne in self.adj.items() if ne}
        self.ordinary={u:{t for t in oc if u in self.touch[t]} for u in base}
        for u,ne in self.ordinary.items():
            if u in self.exposed:
                assert len({t[2] for t in ne})<=1
            elif ne:
                assert set.intersection(*(set(ts[t]) for t in ne))
        for t in internal:
            a=t[2]
            y,z=(only(set(u)-{a}) for u in self.touch[t])
            p=base.get(side(y,z))
            if p and p+a in f:
                self.collisions[t]=p+a
        self.w=defaultdict(set)
        for t in internal:
            for u in self.touch[t]:
                a=t[2]
                b=only(set(u)-{a})
                c=only(set(only(self.touch[t]-{u}))-{a})
                for z in set(''.join(f))-h-{base[u]}:
                    if word(u+z) in ts:
                        assert z not in t
                        if owner.get((b,z))!=c:
                            assert (a,z) in owner
                            self.w[a,b,z].add((c,t[:2]))
        self.singleton={u for u in base if len(self.adj[u])==1}
        self.parent={u:only(self.touch[only(self.adj[u])]-{u}) for u in self.singleton}
        self.start={u:{s for s in self.adj[p]-self.adj[u] if self.labels[s[:2]]==1}
                    for u,p in self.parent.items() if only(self.adj[u]) in self.collisions}

    def check(self,prescribed,resolve):
        base,owner=self.base,self.owner
        if not prescribed<=self.singleton or prescribed&{self.parent[u] for u in prescribed}:
            return None
        for u in prescribed&self.start.keys():
            if not self.start[u]:
                return None
        soft=set()
        if resolve:
            soft={u for u in self.start.keys()-prescribed if len(self.adj[self.parent[u]])>=2}
        leaves=prescribed|soft
        assert not leaves&{self.parent[u] for u in leaves}
        w={k:v for k,v in self.w.items() if side(*k[:2]) not in prescribed}
        common=defaultdict(set)
        # Check which pairings the extra cancellation and joint tests would ban.
        dangerous=set()
        for (a,b,z),left in w.items():
            c=owner[a,z]
            for t in self.ordinary[side(a,c)]:
                if t[2]!=c or (z in self.ends and t not in self.internal):
                    continue
                v=only(set(t[:2])-{z})
                d=owner[c,v]
                if b==d or not any(j!=d for j,l in left):
                    return None
                assert owner.get((d,z))==b and v not in self.ends
                if z not in self.ends:
                    dangerous.update((s,side(a,b)) for s,e in self.collisions.items()
                                     if e==z+a and side(a,b) in self.touch[s])
            for (p,d,y),right in w.items():
                if p!=c or y!=z:
                    continue
                choices=[(j,k) for (j,l),(k,r) in product(left,right) if l!=r]
                if choices:
                    if b!=d:
                        if not any(len({b,d,j,k})==4 for j,k in choices):
                            return None
                        raise AssertionError("rank-forbidden opposite requests")
                    if self.ordinary[side(a,c)]:
                        return None
                    common[side(a,c)].add(b)
                    dangerous.update((s,side(a,b)) for s,e in self.collisions.items()
                                     if e==z+a and side(a,b) in self.touch[s])
        for t,u in dangerous:
            other=only(self.touch[t]-{u})
            if resolve:
                assert other in leaves   # independent check of Lemma 2 on these inputs
            elif other not in prescribed:
                return None
        return soft,dict(common),dangerous

def augmentation():
    old='abR ahS ajD cbD ckS bhT acT'.split()
    new='aRS cDS abD ahT cbT xaj xbh xck'.split()
    original=set().union(*(pairs(z) for z in old))
    assert len(original)==21
    allowed=original|{"RS","DS"}|{side(k,"x") for k in "abchjk"}
    used=set().union(*(pairs(z) for z in new))
    assert used<=allowed and len(used)==24
    print("exchange triangles",len(old),len(new),"edges",len(original),len(used))

if __name__=='__main__':
    augmentation()
    for name,(case,names) in (R|Q|MIX).items():
        graph=Graph(case)
        prescribed={word(z[:2]) for z in names.split()}
        assert {word(z) for z in names.split()}=={graph.native[v] for v in prescribed}
        previous=graph.check(prescribed,False)
        current=graph.check(prescribed,True)
        assert current is not None
        if name in R:
            assert previous is not None
        print(f"{name:20}",graph.q, int(previous is not None),
              len(prescribed),len(current[0]),len(current[1]),len(current[2]))
