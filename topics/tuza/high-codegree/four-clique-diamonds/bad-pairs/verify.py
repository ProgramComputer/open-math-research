"""Audit the rooted Hall-pair census and edge-disjoint packing/cover certificates."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import gzip
import json

HERE = Path(__file__).resolve().parent
FIVE = tuple(combinations(range(5), 2))
BIJECTIONS = tuple(permutations(range(5)))


def require(test, reason):
    if not test:
        raise ValueError(reason)


def edges_in(vertices):
    return set(combinations(sorted(vertices), 2))


def graph_from_graph6(code):
    n = ord(code[0])-63
    require(0 < n <= 11, 'unexpected graph6 header')
    bits = ''.join(f'{ord(x)-63:06b}' for x in code[1:])
    ordered = [(i,j) for j in range(n) for i in range(j)]
    require(len(bits) == ((len(ordered)+5)//6)*6, 'wrong graph6 bit length')
    return n, {e for b,e in zip(bits, ordered) if b == '1'}


def neighborhood(E,v):
    return {b if a == v else a for a,b in E if v in (a,b)}


def unlabelled_site(G, priv, rim):
    # Add vacant slots explicitly. Permute all five slots; a minimum always has
    # the smallest private edge mask before the contact masks are compared.
    private = tuple(priv) + (None,)*(5-len(priv))
    def has(a,b):
        return a is not None and b is not None and tuple(sorted((a,b))) in G
    mask = sum(1<<k for k,(i,j) in enumerate(FIVE) if has(private[i],private[j]))
    contacts = tuple(sum(1<<i for i in range(5) if has(v,private[i])) for v in rim)
    return min_private((mask,*contacts))


@cache
def edge_images(g):
    def transform(p):
        return sum(1<<k for k,(i,j) in enumerate(FIVE) if g>>FIVE.index(tuple(sorted((p[i],p[j]))))&1)
    values = tuple(transform(p) for p in BIJECTIONS)
    return min(values),tuple(p for p,v in zip(BIJECTIONS,values) if v == min(values))


@cache
def min_private(site):
    m,possible = edge_images(site[0])
    return (m,*min(tuple(sum(1<<j for j,v in enumerate(p) if mask>>v&1)
                            for mask in site[1:]) for p in possible))


def independent_domain(data):
    rims=defaultdict(set)
    roles=Counter()
    origins={}
    counts=Counter()
    for code,status,certificate in data:
        n,G=graph_from_graph6(code)
        tris=[t for t in combinations(range(n),3) if edges_in(t)<=G]
        T=[{t for t in tris if u in t} for u in range(n)]
        red=[u for u,row in enumerate(T) if len(row)==5]
        require(max(map(len,T))<=5 and all(2<=len(neighborhood(G,u))<=5 for u in range(n)),
                'outside supplied ordinary connected-domain degree bounds')
        seen={0}
        while True:
            nxt=seen.union(*(neighborhood(G,v) for v in seen))
            if nxt==seen:break
            seen=nxt
        require(len(seen)==n,'input link disconnected')
        require(any(len(set().union(*(T[u] for u in S)))<2*r for r in range(1,len(red)+1)
                    for S in combinations(red,r)),'input link passes the Hall test')
        if status=='packing':
            center=n
            E=G|{(v,center) for v in range(n)}
            verify_certificate(E,*certificate,centers={center},saturation=True)
            counts['single']+=1
            continue
        require(status=='NO' and certificate is None,'unexpected input record')
        counts['paired']+=1
        for u in red:
            adjacent=neighborhood(G,u)
            priv=sorted(set(range(n))-adjacent-{u})
            require(len(adjacent)==5,'root meets a different number of pages')
            # First enumerate the 120 actual orders, then retain those attaining
            # the smallest common graph. No root representative has been discarded.
            labelled=[(sum(1<<j for j,(a,b) in enumerate(FIVE)
                           if tuple(sorted((order[a],order[b]))) in G),order)
                      for order in permutations(sorted(adjacent))]
            minimum=min(m for m,_ in labelled)
            roles[minimum]+=1
            for m,order in labelled:
                if m==minimum:
                    site=unlabelled_site(G,priv,order)
                    rims[m].add(site)
                    origins.setdefault((m,site),(code,u,order,tuple(priv)))
    pairs=set()
    for m,sites in rims.items():
        _,auts=edge_images(m)
        rotations={s:tuple(min_private((s[0],*(s[i+1] for i in p))) for p in auts) for s in sites}
        # Every rooted orientation on either side is present. Form the whole
        # Cartesian product before quotienting by simultaneous rim symmetry.
        for a,b in product(sites,repeat=2):
            reps=zip(rotations[a],rotations[b])
            pairs.add((m,*min(tuple(sorted(r)) for r in reps)))
    return sorted(pairs),counts,roles,origins


def forced(row):
    m,*sites=row
    E={(0,1)} | {(v,c) for v in (0,1) for c in range(2,7)}
    E.update((a+2,b+2) for i,(a,b) in enumerate(FIVE) if m>>i&1)
    for c,(mask,*parents) in enumerate(sites):
        offset=7+5*c
        exterior={(offset+a,offset+b) for i,(a,b) in enumerate(FIVE) if mask>>i&1}
        exterior.update((2+t,offset+i) for t,p in enumerate(parents) for i in range(5) if p>>i&1)
        E.update(exterior)
        E.update((c,v) for e in exterior for v in e if v>=offset)
    return E


@cache
def closed_from_source(c,site,origin):
    code,peer,tips,priv=origin
    n,G=graph_from_graph6(code)
    private=priv+(None,)*(5-len(priv))
    for perm in BIJECTIONS:
        slots=tuple(private[j] for j in perm)
        mapping={peer:1-c,**dict(zip(tips,range(2,7)))}
        mapping.update({x:7+5*c+i for i,x in enumerate(slots) if x is not None})
        require(len(mapping)==n,'source vertex omitted')
        induced={tuple(sorted((mapping[a],mapping[b]))) for a,b in G}
        off=7+5*c
        mask=sum(1<<k for k,(i,j) in enumerate(FIVE) if (off+i,off+j) in induced)
        contacts=tuple(sum(1<<j for j in range(5) if (2+t,off+j) in induced) for t in range(5))
        if (mask,*contacts)==site:
            vertices=set(mapping.values())|{c}
            edges=induced|{tuple(sorted((c,u))) for u in mapping.values()}
            return vertices,edges
    raise ValueError('could not recover complete source link')


def verify_certificate(E,packing,cover,centers,saturation=False):
    X=set(map(tuple,cover))
    require(len(cover)==len(X)<=2*len(packing) and X<=E and packing,'invalid cover')
    spent=set()
    for t in packing:
        tri=edges_in(t)
        require(len(t)==3 and len(set(t))==3 and tri<=E and tri.isdisjoint(spent),'invalid packing')
        spent|=tri
    marked=spent-X
    require(marked,'empty deleted set')
    for a,b in marked:
        common=neighborhood(E,a)&neighborhood(E,b)
        require(a in centers or b in centers or saturation and len(common)==5,'unsafe ambient mark')
        require(all(X&edges_in((a,b,v)) for v in common),'marked triangle uncovered')


def main():
    data=[json.loads(s) for s in (HERE/'input.jsonl').read_text().splitlines()]
    require(len({d[0] for d in data})==len(data)==84,'input source list')
    pairs,counts,roles,origins=independent_domain(data)
    require(counts=={'single':30,'paired':54},'wrong source totals')
    certs={}
    with gzip.open(HERE/'literals.jsonl.gz','rt') as f:
        for ln in f:
            i,P,X=json.loads(ln)
            require(i not in certs,'duplicate case')
            certs[i]=(P,X)
    by_rim=defaultdict(Counter)
    hist=Counter()
    for i,row in enumerate(pairs):
        E=forced(row)
        N={v:neighborhood(E,v) for e in E for v in e}
        for c,site in enumerate(row[1:]):
            vertices,closed=closed_from_source(c,site,origins[row[0],site])
            require(vertices==N[c]|{c} and E&edges_in(vertices)==closed,'incorrect closed neighborhood')
        if any(len(N[a]&N[b])>5 for a,b in E):
            require(i not in certs,'redundant book case')
            by_rim[row[0]]['book']+=1
            continue
        require(i in certs,'missing certificate')
        P,X=certs.pop(i)
        verify_certificate(E,P,X,centers={0,1})
        by_rim[row[0]]['certificate']+=1
        hist[len(P),len(X)]+=1
    require(not certs,'unknown certificate id')
    require(len(pairs)==25760 and sum(z['certificate'] for z in by_rim.values())==13267,'unexpected total')
    print('84 supplied links fail Hall; 30 verified single-center certificates; 54 inputs to pairing')
    print('Labelled roots',dict(sorted(roles.items())))
    print('Book contradictions and valid literals by rim',dict(sorted(by_rim.items())))
    print('Pairs',len(pairs),'size distribution (packed, selected)',dict(sorted(hist.items())))


if __name__ == '__main__':
    main()
