"""Independently compare edge-level reductions and the exterior marking condition."""
from functools import cache
from itertools import combinations
from pathlib import Path
import json

C=tuple(range(5))
EDGES=tuple(combinations(C,2))
TRIPLES=tuple(combinations(C,3))
pairset=lambda t:frozenset(combinations(t,2))
clique_tris=[pairset(t) for t in TRIPLES]
unions=list({a|b for a,b in combinations(clique_tris,2) if not a&b})
Xlist=[pairset(v)|pairset(tuple(i for i in C if i not in v)) for v in TRIPLES]


def direct(contacts,extra=()):
    vertices=tuple(range(5+len(contacts)))
    E=set(EDGES)|{(c,5+i) for i,T in enumerate(contacts) for c in T}|set(extra)
    bits={e:1<<i for i,e in enumerate(sorted(E))}
    name=[];tm=[];page=[];forced=[]
    edge_tris={e:0 for e in bits.values()}
    for t in combinations(vertices,3):
        es=tuple(combinations(t,2))
        if not set(es)<=E:continue
        m=sum(bits[p] for p in es);b=1<<len(tm)
        for e in es:edge_tris[bits[e]] |= b
        name.append(t);tm.append(m)
        if t[1]<5:
            page.append(len(tm)-1)
            forced.append(sum(bits[e] for e in es if e[1]>=5))
    def hit(edges):
        v=0
        while edges:
            b=edges&-edges;edges-=b;v|=edge_tris[b]
        return v
    touch=[hit(m) for m in tm];spokes=[hit(v) for v in forced]
    @cache
    def cover(rem,budget):
        if not rem:return True
        if not budget:return False
        t=tm[(rem&-rem).bit_length()-1]
        while t:
            b=t&-t;t-=b
            if cover(rem&~edge_tris[b],budget-1):return True
        return False
    def search(start,used,affected,prepaid,P):
        if P:
            # Every packed page has its two different mandatory spokes.
            forced_edges=sum(2 for j in P if name[j][-1]>=5)
            if cover(affected&~prepaid,2*len(P)-forced_edges):return True
        for i in range(start,len(page)):
            j=page[i]
            if not used&tm[j] and search(i+1,used|tm[j],affected|touch[j],prepaid|spokes[i],(*P,j)):
                return True
        return False
    return search(0,0,0,0,())


def marks(contacts,first_round=False):
    pairs=[pairset(T) for T in contacts]
    for U in unions:
        free=sorted(set(EDGES)-U)
        for X in Xlist:
            must0={i for i,p in enumerate(pairs) if p&(U-X)}
            if any(not (pairs[i]-U) for i in must0) or len(must0)>len(free):continue
            def assignments(k,marks,M):
                must=must0 if first_round else {i for i,v in enumerate(pairs) if v&((U|M)-X)}
                if must<=marks:
                    return {'U':sorted(U),'X':sorted(X),'M':sorted(M),'marked':sorted(marks)}
                if k==len(free) or len(must-marks)>len(free)-k:return None
                e=free[k]
                for i,p in enumerate(pairs):
                    if i not in marks and e in p:
                        found=assignments(k+1,marks|{i},M|{e})
                        if found:return found
                return assignments(k+1,marks,M)
            witness=assignments(0,set(),set())
            if witness:return witness
    return None


def bare(contacts):
    present=set().union(*(pairset(t) for t in contacts))
    return any(set(a)&set(b) for a,b in combinations(set(EDGES)-present,2))


def main():
    fixtures=json.loads((Path(__file__).parent/'fixtures.json').read_text())
    for f in fixtures:
        contacts=[tuple(r) for r in f['contacts']]
        extra=[tuple(r) for r in f.get('outer_edges',[])]
        direct_result=direct(contacts,extra)
        predicted=bool(marks(contacts))
        assert direct_result==predicted==f['reduction'],f
        if 'first_round' in f:
            assert bool(marks(contacts,True))==f['first_round']
        print(f['name'],direct_result)
    counts=[0,0]
    for mask in range(1024):
        contacts=[e for i,e in enumerate(EDGES) if mask>>i&1]
        answer=bare(contacts)
        assert bool(marks(contacts))==answer
        assert direct(contacts)==answer
        counts[answer]+=1
    assert counts==[26,998],counts
    print('No triple contacts:',counts[0],'obstructed and',counts[1],'reducible labelled pair-presence masks')


if __name__=='__main__':main()
