"""Checks for shared.md. Python 3.10+, assertions enabled."""
from itertools import combinations, product
from fund import build, bundle, family, packable, test_rank, triples, sides

assert __debug__

def gain(natives,labels,removed,added,free=''):
    G=bundle(natives,labels,'',free)
    F,H,X=build(G)
    N=G[0]
    A,B=family(removed),family(added)
    assert packable(N,F)
    assert A<=N and B.isdisjoint(N-A) and len(B)==len(A)+1
    assert packable((N-A)|B,F|X)
    return 1

def switch():
    configurations=list(product(('', 'biT', 'bkT'),('', 'duT', 'dhT')))+[('bdT','')]
    n=0
    for c,j in [('cdR ckS','k'),('ckR cdS','d')]:
        base='abR ahS acT '+c+' a'+j+'J '
        for B,D in configurations:
            all_owners=B+' '+D
            N=base+all_owners
            free=' '.join(v+'T' for v in 'bd' if v not in all_owners)
            remove=base
            add='aRJ cRS a'+j+'S '
            if B=='bkT':
                remove+=B
                add+='abT ckT xah xcd xbk'
            elif D=='dhT':
                remove+=D
                add+='ahT cdT xab xck xdh'
            else:
                remove+=all_owners
                add+='abT cdT xah xck '+' '.join('x'+s[:2] for s in all_owners.split())
            n+=gain(N,'RS RJ',remove,add,free)
    print('early switches',n)

def final():
    base='abR ahS acT ajJ bjT dyT '
    n=gain(base+'cdS ckR cyL chJ akL','RS RJ SL JL',
           'abR ahS cdS ckR acT bjT dyT akL','aSL cRS akR abT cdT xah xck xbj xdy')
    base+='cdR ckS cyJ '
    for l,r in product('dk','bh'):
        N=base+'a'+l+'L c'+r+'L'
        O='RS RJ JL'
        if r=='h':
            n+=gain(N,O,'abR ahS cyJ chL ckS acT bjT dyT','aRS cJL chS abT cyT xah xck xbj xdy')
        elif l=='k':
            n+=gain(N,O,'cdR ckS ajJ akL ahS acT dyT bjT','cRS aJL akS cdT ajT xck xah xdy xbj')
        else:
            n+=gain(N,O,'abR ahS cdR cyJ adL cbL acT dyT','aRS cRJ abL cdL adT cyT xah xcb xdy')
    print('terminal augmentations',n)

def example():
    G=bundle('abR adS aeP afQ agV chR ciS cjP ckQ clV','RS SP PQ QV VR','','')
    F,H,X=build(G)
    native,O,M,E=G
    assert packable(native,F)
    contacts={s for s in triples(F) if len(H.intersection(s))==1}
    assert len(contacts)==10
    for h in 'ac':
        labels={tuple(sorted(set(s)-{h})) for s in contacts if h in s}
        assert labels==O
        tips=set().union(*labels)
        for j in range(1,6):
            for S in combinations(sorted(tips),j):
                if any(set(e)<=set(S) for e in labels):
                    continue
                assert len(set().union(*(set(e)-set(S) for e in labels if set(e)&set(S))))>j
    ranks=test_rank(G)
    assert ranks==[10]*4
    print('shared cycles, contacts',len(contacts),'labels',len(O),'ranks',*ranks[1:])

if __name__=='__main__':
    switch()
    final()
    example()
