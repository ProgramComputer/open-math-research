# Independent check of §5.2 using a global graph on twelve vertices.
from itertools import combinations

def edge(x,y): return tuple(sorted([x,y]))
def edges(s): return {edge(x,y) for x,y in combinations(s,2)}
def Q(i,k): return 3+2*(i%3)+k
def pair(i): return edge(Q(i,0),Q(i,1))
def priv(i): return 9+i
def cross(i): return [edge(Q(i-1,k),Q(i,k)) for k in range(2)]
def check(two):
    centers=range(3)
    C=edges(centers)
    X=set()
    T=[tuple(centers)]
    for i in centers:
        neighbors=[Q(i-1,0), Q(i-1,1), Q(i,0), Q(i,1), priv(i)]
        C.update(edge(i,k) for k in neighbors)
        X.update(edges(neighbors))
    if two:
        for i in [0,2]:
            T.append((i,Q(2,0),priv(i)))
        T += [(0,*pair(0)),(2,*pair(1))]
        T += [(1,*xy) for xy in cross(1)]
    else:
        X.difference_update({pair(1),pair(2)})
        for i in centers:
            T += [(i,*xy) for xy in cross(i)]
    packed = set().union(*(edges(t) for t in T))
    assert len(T)==7 and len(packed)==21 and packed <= (C|X) and len(C)==18
    X -= packed
    cb = {e:1<<i for i,e in enumerate(sorted(C))}
    xb = {e:1<<i for i,e in enumerate(sorted(X))}
    shared=sum(xb.get(pair(i),0) for i in centers)
    assert shared.bit_count()==1
    # Separate triangles into those wholly in C, wholly in X and mixed.
    tc=[]; tx=[]; tm=[]
    for v in combinations(range(12),3):
        E=edges(v)
        if E<=C|X:
            c=sum(cb.get(e,0) for e in E)
            x=sum(xb.get(e,0) for e in E)
            if c and x:
                assert x.bit_count()==1
                tm.append((c,x))
            elif c: tc.append(c)
            else: tx.append(x)
    full=(1<<len(X))-1
    ok=bytearray(full+1)
    # Z is the mask of edges in C that the cover leaves unpaid.
    for Z in range(1<<len(C)):
        budget=8-len(C)+Z.bit_count()
        if budget<0 or any(t&Z==t for t in tc): continue
        W=0
        for c,x in tm:
            if c&Z==c: W |= x
        # If an edge of X is in W and present, we must pay it.
        # Only a shared edge may be paid. All other such edges must be absent.
        if budget: W &= ~shared
        ok[full^W]=1
    # Closing allowed masks downward gives all remainders covered by such Z.
    for i in range(len(X)):
        h=1<<i
        for start in range(0,len(ok),2*h):
            for j in range(start,start+h):
                ok[j]|=ok[j+h]
    count=0
    for r in range(len(ok)):
        if not any(t&r==t for t in tx):
            assert ok[r]
            count+=1
    print(len(X),'eligible terminal edges,',count,'triangle-free graphs, all covered')
check(False)
check(True)
