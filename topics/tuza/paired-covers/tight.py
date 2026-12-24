import itertools as it, sys, math
from pysat.solvers import Cadical195
from pysat.card import CardEnc
from pysat.formula import IDPool
def trial(n,r,k,g=0):
    Q=IDPool(); s=Cadical195()
    pairs=list(it.chain.from_iterable(((2*i,2*i+1),) for i in range(n)))
    E=[(x,y) for x,y in it.combinations(range(2*n),2) if x//2!=y//2]
    def a(x,y,z):
        return Q.id((min(x,y), max(x,y), z))
    def f(z,e):
        return a(*e,z)
    def atleast(X,j):
        if j>len(X):
            s.add_clause([])
        else:
            for c in CardEnc.atleast(X,j,vpool=Q).clauses:
                s.add_clause(c)
    q=n-r
    for l in range(q,n+1):
        if 2*(l-q)-g <= 0: continue
        for J in it.combinations(pairs,l):
            for I in it.product(*J):
                S=[]
                for z in range(k):
                    b=Q.id()
                    s.add_clause([-b]+[f(z,e) for e in it.combinations(I,2)])
                    S.append(b)
                atleast(S,2*(l-q)-g)
    for z in range(k):
        s.add_clause([f(z,e) for e in E])
    # lexicographic symmetry breaker (columns of edges listed by colors)
    for z in range(k-1):
        p=None
        for e in E:
            x,y=f(z,e),f(z+1,e)
            s.add_clause(([p] if p else [])+[x,-y])
            b=Q.id()
            s.add_clause(([p] if p else [])+[-b,x])
            s.add_clause(([p] if p else [])+[-b,-y])
            p=b
    for W in it.combinations(range(2*n),2*(r+1)):
        def gen(W,M):
            if not W:
                yield M; return
            x=W[0]
            for i,y in enumerate(W[1:],1):
                if x//2==y//2:continue
                yield from gen(W[1:i]+W[i+1:],M+[(x,y)])
        for M in gen(W,[]):
            for Y in it.permutations(range(k),r+1):
                s.add_clause([-f(z,e) for e,z in zip(M,Y)])
    print('start',n,r,k,s.nof_vars(),s.nof_clauses(),flush=True)
    v=s.solve()
    print('done',n,r,k,v,flush=True)
    if v:
        A=set(s.get_model())
        print([[e for e in E if f(z,e) in A] for z in range(k)], flush=True)
for arg in sys.argv[1:]:
    trial(*map(int,arg.split(',')))
