from expanded import build, bipartite, external_expansion
from collections import Counter, defaultdict
from itertools import combinations

A,hubs=build(4)
common={0,1,15,18,22,'z'}
assert len(common)==6
def name(u,i): return u if u in common else (u,i)
G=defaultdict(set)
for i in range(2):
    for u,nb in A.items():
        G[name(u,i)] |= {name(v,i) for v in nb}
V=set(G)
H=V-{'z'}

def marks(S):
    return {u for u in S if not bipartite(G,G[u]&S)}

def closure(S):
    initial=marks(S)
    marked=initial.copy()
    while True:
        old=len(marked)
        for u,v in combinations(marked,2):
            if v in G[u]: marked.update(G[u]&G[v]&S)
        if len(marked)==old: break
    assert marked==S
    return S-initial

assert marks(H)=={name(h,i) for i in range(2) for h in hubs}
nbad=0
for x,y in combinations(marks(H),2):
    if x in G[y]:
        if y in {0,1}: x,y=y,x
        assert x in {0,1}
        S=H&G[x]&G[y]
        assert S=={('x',y[1]),('y',y[1])}
        for exc in S:
            assert not bipartite(G,(H-{exc})&G[x])
            assert bipartite(G,(H-{exc})&G[y])
        nbad+=1
npairs=0
for exc in V:
    fresh=closure(V-{exc})
    if exc!='z':
        assert not fresh
        assert len(H&G[0]-{exc})>=3 # unless exc is 0 itself
        u=1 if exc==0 else 0
        assert len((V-{exc})&G[u]&G['z'])>=3
    for x in fresh:
        closure(V-{exc,x})
        npairs+=1
print('Vertices, edges, bad edges, two-deletion tests',len(V),sum(map(len,G.values()))//2,nbad,npairs)
# Verify private links exactly.
q=Counter()
for v in V-common:
    u,i=v
    assert G[v]=={name(t,i) for t in A[u]}
    for w in A[u]:
        assert G[v]&G[name(w,i)]=={name(t,i) for t in A[u]&A[w]}
    row=external_expansion(G,v)
    assert row[-1]>0
    q[row]+=1
print('Private',q)
# Every eligible set in a restriction of a link induces maximum degree <=1.
# Its external neighborhood belongs to the cover. Test all such sets in the
# uncontracted original links, with weights 2 for private, 1 for shared.
def wt(S): return len(S)*2-len(S & common)
def scan(c):
    F=A[c]
    def scan_from(X, vs):
        for i,v in enumerate(vs):
            Y=X|{v}
            if any(len(A[u]&Y)>1 for u in Y): continue
            out=(set.union(*(A[u] for u in Y))&F)-Y
            val=wt(out)-wt(Y)
            assert val>0, (c,Y,out,val)
            yield val
            yield from scan_from(Y,vs[i+1:])
    scores=Counter(scan_from(set(),list(F)))
    return len(F),sum(scores.values()),min(scores)
print('Shared',[(c,scan(c)) for c in common])
