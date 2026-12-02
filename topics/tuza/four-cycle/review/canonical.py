"""Generate private isomorphism classes by degree-partition canonicalization."""
from itertools import combinations, permutations, product
from pathlib import Path

def canonical(n,adj):
    degrees=sorted(set(map(int.bit_count,adj)))
    groups=[[i for i in range(n) if adj[i].bit_count()==degree] for degree in degrees]
    best=None
    for blocks in product(*(permutations(group) for group in groups)):
        p=sum(blocks,())
        mask=sum(1<<k for k,(a,b) in enumerate(combinations(range(n),2)) if adj[p[a]]>>p[b]&1)
        if best is None or mask<best:best=mask
    return best

def private_classes():
    rows=[]
    for n in range(7):
        edges=list(combinations(range(n),2));seen=set()
        for mask in range(1<<len(edges)):
            adj=[0]*n
            for k,(a,b) in enumerate(edges):
                if mask>>k&1:adj[a]|=1<<b;adj[b]|=1<<a
            if any(x.bit_count()>4 for x in adj):continue
            c=canonical(n,adj)
            if c in seen:continue
            seen.add(c)
            ca=[0]*n
            for k,(a,b) in enumerate(edges):
                if c>>k&1:ca[a]|=1<<b;ca[b]|=1<<a
            rows.append((n,*ca))
    return rows

if __name__=='__main__':
    rows=private_classes()
    print('\n'.join(' '.join(map(str,row)) for row in rows))
