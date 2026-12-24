"""Check the incidences in the proposed exchanges for isolated reciprocal pairs.

A word abcd denotes an owner abc with apex a and chosen tip d. The words
for the replacement triangles have length three. The optional skip argument
excludes designated letter equalities. The disjoint argument requires designated
page pairs to be edge-disjoint.
No hypothesis of maximal cardinality is imposed. This checks the listed local
exchanges only, not that the prose cases exhaust all possibilities.
"""
from itertools import combinations
from collections import Counter

def edge(a,b):
    return tuple(sorted((a,b)))
def triangle(t):
    return [edge(a,b) for a,b in combinations(t,2)]
def consistent(ps,r):
    """Necessary local tests only. A hinge owner may still be outside ps."""
    if any(len(p)!=len(set(p)) for p in ps):return False
    R={edge(*xy) for xy in r}
    if any(x==y for x,y in R):return False
    owners={}
    legs=set()
    H=[]
    for i,(a,b,c,d) in enumerate(ps):
        R.update((edge(b,d),edge(c,d)))
        legs.update((edge(a,b),edge(a,c)))
        H.append(edge(a,d))
        for e in triangle((a,b,c)):
            if e in owners:return False
            owners[e]=i
    if R & (set(owners)|set(H)) or set(H)&(set(owners)-legs):return False
    dest=[owners.get(e) for e in H]
    if any(d is not None and dest[d]==i and dest.count(d)>1 for i,d in enumerate(dest)):return False
    adj={}
    for x,y in R:
        adj.setdefault(x,set()).add(y)
        adj.setdefault(y,set()).add(x)
    return not any(adj.get(x,set())&adj.get(y,set()) for x,y in R|legs|set(H))

def check(label,owners,out,ins,red='',skip=(),disjoint=()):
    """The entries of out are zero-based indices into the owner list."""
    P=owners.split()
    V=sorted(set(''.join(P+red.split())))
    tests=0
    def walk(groups,known):
        nonlocal tests
        apply=lambda w:tuple(groups.get(x,x) for x in w)
        pp=list(map(apply,P))
        rr=list(map(apply,red.split()))
        if not consistent(pp,rr):return
        if len(groups)==len(V):
            if any(groups[x]==groups[y] for x,y in skip):return
            if any(set(triangle(apply(t))) & set(triangle(apply(u))) for t,u in disjoint):return
            tests+=1
            available={edge(*e) for e in rr}
            for i,(a,b,c,d) in enumerate(pp):
                if i in out:available.update(triangle((a,b,c)))
                available.update((edge(b,d),edge(c,d)))
            additions=list(map(apply,ins.split()))
            if any(len(set(t))!=3 for t in additions):
                raise AssertionError((label,groups,additions))
            uses=Counter(e for tri in additions for e in triangle(tri))
            if not set(uses)<=available or max(uses.values())>1 or len(ins.split())!=len(out)+1:
                raise AssertionError((label,groups,set(uses)-available,[e for e in uses if uses[e]>1]))
            return
        # Choose the next letter's class among the earlier representatives
        # or give it a new class. Only equality constraints can accumulate,
        # so an already inconsistent partition cannot become consistent.
        x=V[len(groups)]
        for z in known+[x]:
            walk({**groups,x:z},known+([x] if z==x else []))
    walk({},[])
    print(label,tests)
    assert tests
def main():
    for F,ft in [('',''),(' svky',' vky'),(' vsky',' sky')]:
        red='vs' if not F else ''
        for B,bp,sk in [('vxwp','xwp',['pz','pt','pd']),('xvwp','vwp',['ps'] if not F else ['py'])]:
            check('first '+B+F,'vztx szdx '+B+F,range(3+bool(F)),'vzs vxt xzd '+bp+ft,red,skip=sk)
        for J,jp in [('', ''),(' twap',' wap'),(' wtap',' tap')]:
            check('fourth start '+F+J,'vztx vxwz szdx'+F+J,range(3+bool(F)+bool(J)),'vzs vxt ztw xzd'+ft+jp,
                  red+(' tw' if not J else ''),disjoint=[(ft.strip(),jp.strip())] if F and J else [])
        check('first both '+F,'vztx szdx vxwp sxqr'+F,range(2,4+bool(F)),'vsx xwp xqr'+ft,red,skip=['pr'])
        out=range(4+bool(F))
        Q='vztx szdx sxqt '
        check('second (s)'+F,Q+'stap'+F,out,'vzs xzt sdx qst tap'+ft,red)
        if F!=' vsky':
            check('second (t)'+F,Q+'tsap'+F,out,'vzs xzt sdx qst sap'+ft,red,skip=['pv'])
        if not F:
            check('second (t) red',Q+'tsav',out,'vzs xzt sdx qst atv',red)
    check('second (t) blue','vztx szdx sxqt tsap vxwt vsky',range(5),'sap tvw stz xqt sdx vxz')
    check('mixed','vztx szdx sxqd svky sybk yxad xvwy', range(6),'sbk sdq xzt vky xad vsz sxy')
    for b,c in ['tw','wt']:
        P='vztx vxwz szdx '
        f=lambda w:w.replace('b',b).replace('c',c)
        check('fourth (i) '+b,P+'svky '+f('bcyk'),[0,1,4],f('vby cky twz vcx'))
        for j in ['bcky','bcyk']:
            check('fourth (ii) '+b+j,P+'vsky '+f(j),range(5),f('vkc sky vzs xzd twz vbx'))
        check('fourth (iii) '+b,P+'vsky '+f('bcsy'),[0,1,2,4],f('bsz csy vbx vcz xzd'))
if __name__=='__main__':main()
