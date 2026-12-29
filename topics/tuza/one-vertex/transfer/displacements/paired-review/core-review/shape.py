"""Enumerate local supports in the nonstar case and test named exchanges."""
from check import *

def powers(items):
    seq=sorted(items)
    for j in range(len(seq)+1):
        for sel in combinations(seq,j):
            yield frozenset(sel)

def classify_support():
    # A and B are edge sets induced on the common four-vertex support.
    # Every incoming vertex has all its ordinary neighbors in the support.
    V=set('0123')
    edges={frozenset(pair) for pair in combinations(V,2)}
    graphs=[A for A in powers(edges) if all(sum(e<=X for e in A)<3 for X in map(set,combinations(V,3)))]
    cases=Counter()
    for I in powers(V):
        if len(I)<2:
            continue
        # Dirty edges are a matching on incoming vertices determined at T.
        for dirty in powers({e for e in edges if e<=I}):
            if len(set().union(*dirty))!=2*len(dirty):continue
            usable=[]
            for G in graphs:
                if any(len(set().union(*(e for e in G if e&U))-U)<=len(U)
                       for U in independent_sets(I,G)):
                    continue
                clean={e for e in G if e&I and e not in dirty}
                if len(matching(clean))==2:
                    usable.append((G,clean))
            for (A,P),(B,Q) in product(usable,repeat=2):
                if any(e.isdisjoint(f) for e in P for f in Q):
                    continue
                b,k=sorted(I)
                def N(G,i):
                    return set().union(*(e-{i} for e in G if i in e))
                h=only(N(A,b)-{k})
                j=only(N(A,k)-{b})
                assert {h,j}==V-I
                assert N(A,b)=={h,k} and N(A,k)=={j,b}
                assert N(B,b)=={j,k} and N(B,k)=={h,b}
                cases[(len(I),len(dirty))]+=1
    print("ordered local paths by incoming vertices and dirty edges",sorted(cases.items()))

def exchange(old,new,ordinary):
    A=words(old)
    B=words(new)
    assert len(B)==len(A)+1
    before=set().union(*(pairs(t) for t in A))
    assert len(before)==len(A)*3
    allowed=before|words(ordinary)|{side('x',h) for h in set(old) if h.islower()}
    after=set().union(*(pairs(t) for t in B))
    assert len(after)==3*len(B)
    assert after<=allowed
    return len(A),len(B)

def exchanges():
    plain='abR ahS ckY cbU acT'
    fresh='aRS cYU abT ckT xah xcb'
    missing=exchange(plain,fresh,'RS YU bT kT')
    free=exchange(plain+' klT',fresh+' xkl','RS YU bT')
    assert missing==(5,6) and free==(6,7)
    print('free bT with kT free, packed',missing,free)
    cases=0
    for h,r in product('hj','hjr'):
        if r==h:continue
        for P in 'RSYUP':
            # Future identification of P with either witness label is legal.
            # Choosing the orientation of the two rows gives h different from r.
            remove=plain.replace('h',h)+' klT biT i'+r+P
            insert=fresh.replace('h',h)+' xkl iT'+P+' xi'+r
            assert exchange(remove,insert,'RS YU T'+P)==(8,9)
            cases+=1
    print('internal opposite contact at biT, variants of 8 to 9',cases)

if __name__=='__main__':
    classify_support()
    exchanges()
