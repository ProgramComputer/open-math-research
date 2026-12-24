"""Finite audit of the prescribed-edge recipes at orders 5 through 9."""
from itertools import combinations, combinations_with_replacement, permutations, product

def pairs(vertices):
    return {frozenset(p) for p in combinations(vertices, 2)}

def select(vertices, size):
    return frozenset(sorted(vertices)[:size])

def triples(vertices):
    return [frozenset(t) for t in combinations(vertices, 3)]

def pairings(four):
    a,b,c,d = sorted(four)
    return [[frozenset((a,t)), four-{a,t}] for t in (b,c,d)]

plane = set()
for x,y in product(range(3),repeat=2):
    for a,b in [(1,0),(0,1),(1,1),(1,2)]:
        plane.add(frozenset((x+i*a)%3 + 3*((y+i*b)%3) for i in range(3)))
assert len(plane) == 12

def audit(n,A,B):
    if len(A)<len(B):
        A,B = B,A
    C = frozenset(range(n))
    e = frozenset((0,1))
    M,N = [],[]
    if n==5:
        if len(A)==5:
            cd = select((B if len(B)>=4 else C)-e,2)
            c,d = sorted(cd)
            M = [frozenset((0,c)),frozenset((1,d))]
            N = [cd] if len(B)>=4 else []
        elif len(A)==len(B)==4:
            ends = [(a,b) for a,b in permutations(e) if a in A and b in B]
            if ends:
                a,b = ends[0]
                c,d = next((c,d) for c in A-e for d in B-e if c!=d)
                M,N = [frozenset((a,c))],[frozenset((b,d))]
            else:
                a, = A & e
                c,d = sorted(select(A-e,2))
                M,N = [frozenset((a,c))],[frozenset((c,d))]
        elif (len(A),len(B))==(4,3):
            choices = [A-p for p in pairs(A & B) if A-p!=e]
            M = [choices[0] if choices else A & B]
        elif len(A)>=3:
            M = [next(iter(pairs(A)-{e}))]
        omit = set(M+N+[e])
        cycle = next({frozenset((a,b)),frozenset((b,c)),frozenset((c,d)),frozenset((d,a))}
                     for a,b,c,d in permutations(C,4)
                     if omit <= {frozenset((a,b)),frozenset((b,c)),frozenset((c,d)),frozenset((d,a))})
        interior = [t for t in triples(C) if not pairs(t)&cycle]
        assert len(interior)==2
        # Use a split requiring no further spokes.
        def fits(S,T):
            return S<=T or S.isdisjoint(T)
        X = next(P for P in pairs(C) if fits(A.difference(*M),P) and fits(B.difference(*N),P))
    elif n==6:
        if len(A)==6:
            Q = select((B if len(B)>=4 else C)-e,2)
            P = C-e-Q
            M = [P]
            N = [Q] if len(B)>=4 else []
            X = P | {0}
        else:
            P = select(A-e,2) if len(A-e)>=2 else select(C-e,2)
            Q = C-e-P
            M = [P] if len(A-e)>=2 else []
            remain = A.difference(*M)
            X = remain | select(C-remain,3-len(remain))
        interior = [frozenset(sorted(R)[i] for R,i in zip((e,P,Q),bits))
                    for bits in product(range(2),repeat=3) if sum(bits)%2==0]
    elif n==7:
        Y = e | select(((A|B)-e) or (C-e),1)
        X = C-Y
        interior = [p|{t} for t,match in zip(sorted(Y),pairings(X)) for p in match]
        def options(L):
            return [[]]+[[p] for p in pairs(L&Y)-{e}]
        M,N = max(((m,q) for m in options(A) for q in options(B) if not set(m)&set(q)),
                  key=lambda z:len(z[0])+len(z[1]))
    elif n==8:
        X = frozenset(range(4))
        Y = C-X
        H,L = A&Y,B&Y
        swap = len(H)<len(L)
        if swap:
            H,L = L,H
        if len(H)+len(L)>=7:
            N = [select(L,2)]
            M = [Y-N[0]]
        elif len(H)+len(L)>=5:
            M = [select(H,2)]
        if swap:
            M,N = N,M
        ps = [e]+M+N
        left = C.difference(*ps)
        while left:
            ps.append(select(left,2))
            left = left-ps[-1]
        labels = {}
        for t,p in zip(sorted([t for t in plane if 8 in t],key=sorted),ps):
            labels.update(zip(sorted(t-{8}),sorted(p)))
        interior = [frozenset(labels[i] for i in t) for t in plane if 8 not in t]
        assert len(interior)==8
    elif n==9:
        Y = frozenset(range(4))
        X = C-Y
        interior = [t for t in plane if not e<=t]
        assert len(interior)==11
        if len(A&Y)+len(B&Y)>6:
            (M if Y<=A else N).append(frozenset((0,2)))

    Y = C-X
    graph = pairs(C)
    W = pairs(X)|pairs(Y)
    packed = interior[:]
    for h,L,R in [(n,A,M),(n+1,B,N)]:
        graph |= {frozenset((h,i)) for i in L}
        packed.extend(p|{h} for p in R)
        unpaid = L.difference(*R)
        kept = unpaid & X
        if n<=6:
            kept = max(kept,unpaid & Y,key=len)
        if n==7 and A==B==e:
            kept = unpaid & Y
        W |= {frozenset((h,i)) for i in L-kept}
    used = set()
    for t in packed:
        assert len(t)==3
        edges = pairs(t)
        assert edges <= graph and e not in edges and not edges & used
        used |= edges
    assert used - pairs(C) <= W <= graph
    assert len(W)<=2*len(packed)
    assert not any(pairs(t)<=graph-W for t in triples(range(n+2)))

if __name__=='__main__':
    for n in range(5,10):
        count = 0
        for ends in combinations_with_replacement(range(4),2):
            for remainder in combinations_with_replacement(range(4),n-2):
                A,B = (frozenset(i for i,mask in enumerate(ends+remainder) if mask & bit) for bit in (1,2))
                audit(n,A,B)
                count += 1
        print(n,count)
