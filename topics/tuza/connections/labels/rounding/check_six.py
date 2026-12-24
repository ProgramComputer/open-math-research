"""Check the six-owner reduction by ordered owner insertion and subset masks."""
from itertools import combinations, product, permutations
from collections import Counter

def add(S,i):
    # Vertex names are owner-incidence masks. Retain repetitions of private vertices.
    new=set()
    for T in S:
        for n in range(4):
            for I in combinations(range(len(T)),n):
                if any(T[u]&T[v] for u,v in combinations(I,2)):continue
                new.add(tuple(sorted([b+(1<<i if j in I else 0) for j,b in enumerate(T)]+[1<<i]*(3-n))))
    return new

def orbit():
    A=[(0,1,5),(0,2,4),(0,3,6),(1,2,3),(1,4,7),(5,6,7)]
    return {tuple(sorted(sum(1<<p[i] for i,o in enumerate(A) if v in o)
                         for v in range(8))) for p in permutations(range(6))}

def analyze(T):
    blocks=[tuple(j for j,v in enumerate(T) if v>>i&1) for i in range(6)]
    edges={e:i for i,B in enumerate(blocks) for e in combinations(B,2)}
    assert len(edges)==18
    def triangles():
        for a,b in edges:
            for c in range(b+1,len(T)):
                if (a,c) in edges and (b,c) in edges and (a,b,c) not in blocks:
                    yield ((a,b),(a,c),(b,c))
    D=list(triangles())
    if len(D)<4:return 0
    kill={e:sum(1<<i for i,d in enumerate(D) if e in d) for e in edges}
    masks=set(kill.values())-{0}
    costs={0:0}
    def cost(n):
        if n not in costs:
            costs[n]=1+min(cost(n&~b) for b in masks if b&n)
        return costs[n]
    full=(1<<len(D))-1
    if cost(full)<4:return 0
    # A trade of j new triangles covers exactly 3j edges from exactly j owners.
    for j in range(2,7):
        for L in combinations(D,j):
            U={e for d in L for e in d}
            if len(U)==3*j and len({edges[e] for e in U})==j:return 1
    # Prune duplicate choices with the same effect on surviving triangles.
    poss={full}
    for B in blocks:
        poss={M&~kill[e] for M in poss for e in combinations(B,2) if cost(M&~kill[e])>=4}
    return 2+bool(poss)

if __name__=='__main__':
    S={()}
    for i in range(6):S=add(S,i)
    results={T:analyze(T) for T in S}
    c=Counter(results.values())
    assert c[3]==360 and {T for T in S if results[T]==3}==orbit()
    print('systems',len(S),'pass before prescriptions',c[0],'trade',c[1])
    print('pass after prescriptions',c[2],'single exceptional orbit',c[3])
    print('PASS')
