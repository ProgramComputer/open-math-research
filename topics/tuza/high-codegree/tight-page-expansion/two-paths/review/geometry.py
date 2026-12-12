"""Labelled graph checks and canonical signatures for incidence inequalities."""
from functools import cache
from itertools import combinations, permutations


def require(test, message):
    if not test:
        raise ValueError(message)


def bits(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def pair_graph(sites):
    g=[0]*17
    def join(a,b):
        g[a] |= 1<<b
        g[b] |= 1<<a
    join(0,1)
    for t in range(2,7):
        join(t,0)
        join(t,1)
    for a in (2,3,4):
        for b in (5,6):
            join(a,b)
    for c,(internal,*contacts) in enumerate(sites):
        first=7+5*c
        for k,(a,b) in enumerate(combinations(range(5),2)):
            if internal & (1<<k):
                join(first+a,first+b)
        for t,mask in enumerate(contacts,2):
            for a in bits(mask):
                join(t,first+a)
        for v in range(first,first+5):
            if g[v]:
                join(c,v)
    return g


def inside(g,mask):
    return sum((mask & g[v]).bit_count() for v in bits(mask))//2


def check_literal(g,packing,selection):
    selected=set(map(tuple,selection))
    require(packing and len(selected)==len(selection)<=2*len(packing),'invalid budget')
    require(all(0<=a<b<len(g) and g[a] & (1<<b) for a,b in selected),'nonedge selected')
    used=set()
    for t in packing:
        es=set(combinations(sorted(t),2))
        require(len(set(t))==len(t)==len(es)==3 and used.isdisjoint(es),'nontriangle or packing overlap')
        require(all(0<=a<b<len(g) and g[a] & (1<<b) for a,b in es),'packed nonedge')
        used.update(es)
    marks=used-selected
    require(marks and all(a in (0,1) for a,b in marks),'unknown mark')
    for a,b in marks:
        for c in bits(g[a]&g[b]):
            require(selected.intersection(combinations(sorted((a,b,c)),2)),'uncovered marked triangle')


@cache
def canonical(k,left,right):
    # Enumerate the common-rim labels simultaneously. A side is encoded by
    # its private-edge flag and the sorted individual private contact rows.
    variants=[]
    for p in permutations(range(k)):
        def side(s):
            rows,flag=s
            result=tuple(sorted(sum(1<<j for j,i in enumerate(p) if m & (1<<i)) for m in rows))
            return flag,result
        variants.append(tuple(sorted((side(left),side(right)))))
    return k,min(variants)


def decode_type(record):
    k,sides=record
    arms=[]
    for n,(edge,contacts) in sides:
        require(k in (2,3) and len(contacts)==k and 0<=n<=4-k,'signature dimensions')
        require(all(0<=s<1<<n for s in contacts) and edge in (0,1) and (not edge or n==2),'invalid contact row')
        rows=tuple(sorted(sum(1<<j for j,m in enumerate(contacts) if m & (1<<i)) for i in range(n)))
        arms.append((rows,bool(edge)))
    return canonical(k,*arms)


def observed(g,observer_neighbors,x,y):
    nx=g[x] & observer_neighbors & ~(1<<y)
    ny=g[y] & observer_neighbors & ~(1<<x)
    common=nx & ny
    k=common.bit_count()
    if k not in (2,3) or any(g[v]&common for v in bits(common)):
        return None
    rim=tuple(bits(common))
    def arm(private):
        ps=list(bits(private))
        rows=tuple(sorted(sum(1<<j for j,t in enumerate(rim) if g[v] & (1<<t)) for v in ps))
        return rows,bool(len(ps)==2 and g[ps[0]] & (1<<ps[1]))
    if (nx^common).bit_count()>4-k or (ny^common).bit_count()>4-k:
        return None
    return canonical(k,arm(nx^common),arm(ny^common))


def graph6(code):
    n=ord(code[0])-63
    require(n in (10,11) and len(code)==1+(n*(n-1)//2+5)//6,'malformed graph6')
    g=[0]*n
    bit=0
    for b in range(n):
        for a in range(b):
            if (ord(code[1+bit//6])-63) & (32>>(bit%6)):
                g[a]|=1<<b
                g[b]|=1<<a
            bit+=1
    return g
