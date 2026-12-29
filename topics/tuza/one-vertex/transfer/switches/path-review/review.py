"""Independent finite checks of the odd and weak path examples, Python 3.10+."""
from functools import cache
from itertools import combinations

def edges(t):
    return frozenset(frozenset(e) for e in combinations(t,2))

def triangles(E):
    V = sorted(set().union(*E))
    return {edges(t) for t in combinations(V,3) if edges(t)<=E}

def maximum_packing(T):
    # Partition by whether a most-conflicted triangle belongs to a packing.
    # Independent blocks in the conflict graph can be solved separately.
    @cache
    def best(t):
        if not t:
            return 0
        pivot=max(t,key=lambda p:sum(bool(p & r) for r in t))
        block={pivot}
        todo=[pivot]
        while todo:
            p=todo.pop()
            for r in t-block:
                if p&r:
                    block.add(r)
                    todo.append(r)
        if len(block)<len(t):
            return best(frozenset(block))+best(t-block)
        return max(best(t-{pivot}),1+best(frozenset(r for r in t if not r&pivot)))
    return best(frozenset(T))

def cover(T):
    # Branch on a triangle, buying one of its three edges.
    @cache
    def solve(t):
        if not t:
            return ()
        e=next(iter(t))
        return min(((x,)+solve(frozenset(r for r in t if x not in r)) for x in e),key=len)
    return solve(frozenset(T))

def inspect(P,O,M,free,expect):
    q=len(P)
    H={u for a,b,_ in P for u in (a,b)}
    B={frozenset((a,b)) for a,b,_ in P}
    owneredges=set().union(*(edges(p) for p in P))
    assert len(B)==q and len(owneredges)==3*q
    M=set(map(frozenset,M))
    assert len(set().union(*M))==2*len(M)
    E=owneredges|M|set(map(frozenset,O+free))
    star={frozenset(('x',v)) for v in H}
    F=triangles(E)
    K=triangles((E-M)|star)
    assert all(sum(len(H & e)==1 for e in t)==2 for t in F)
    assert sum(len(H & e)==1 for e in E)<2*q+2
    assert maximum_packing(K)==q
    assert (len(F),len(K))==expect
    contacts={t for t in F if not t&B}
    c=cover(contacts)
    assert all(set(c)&t for t in contacts)
    print(f'q={q}, #F={len(F)}, #K={len(K)}, contacts={len(contacts)}, contact cover={len(c)}')
    return F, K, contacts

def weak():
    # A...G denote T0...T6. a...f denote h0...h5.
    P='abB bcC cdD deE efF faG auA'.split()
    F,K,C=inspect(P,'AB CD EF GA'.split(),'BC DE FG AZ'.split(),['uZ'], (15,18))
    assert F=={edges(t) for t in P+'aAB bBC cCD dDE eEF fFG aGA uAZ'.split()}
    assert K-C=={edges(t) for t in P}|{edges(t[:2]+'x') for t in P}
    choices=[edges(t) for t in 'aAB bBC cCD dDE eEF fFG aGA'.split()]
    for i,c in enumerate(choices):
        hit=[j for j in range(6) if c & edges(P[j])]
        assert hit==[j for j in (i-1,i) if 0<=j<6]
    assert [(i,j) for i,j in combinations(range(7),2) if choices[i]&choices[j]]==[(0,6)]
    assert choices[0]&choices[6]=={frozenset('aA')}
    assert maximum_packing(F)==7
    assert len(cover(C))==7

def core():
    # Generate the hexagon by symmetry, with fresh leaves for pendants.
    P=[]
    O=[]
    M=['AC']
    leaves=iter('ghijklmnopqr')
    for a,b,c,D,F,G,H,A,C in ('abcDFGHAC','cdeIJKLCE','efaMNOPEA'):
        P.extend([a+b+D,b+c+F])
        P.extend(b+next(leaves)+v for v in (A,C,G,H))
        M.append(D+F)
        O.extend((D+A,F+C,G+A,H+C))
    P.extend(['asA','ctC','euE'])
    F,K,T=inspect(P,O,M,[],(49,66))
    paid={frozenset(x) for x in M}
    paid.update(frozenset(('x',h)) for h in 'abcdef')
    for a,b,t in P:
        paid.add(frozenset((a,t) if t in 'ACE' else (a,b)))
    assert len(paid)==31 and all(paid&t for t in F|K)
    # Exact cost if all bases are kept.
    packing=[edges(t) for t in 'aAD dEL eEJ dIJ bDF bCH fAP fEO cCI fMN dCK bAG'.split()]
    marked=set(map(frozenset, 'aA bA fA bC cC dC dE eE fE DF IJ MN'.split()))
    assert set(packing)<=T
    assert len(set().union(*packing))==3*len(packing)
    assert len(packing)==len(marked)==12 and all(marked&t for t in T)

if __name__=='__main__':
    weak()
    core()
