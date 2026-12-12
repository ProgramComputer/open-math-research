"""Enumerate small link graphs with one specified six-clique incident edge."""
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import json

def bit_positions(mask):
    return (i for i in range(mask.bit_length()) if mask >> i & 1)

def private_graphs(p):
    edges = list(combinations(range(p), 2))
    orders = [[edges.index(tuple(sorted((perm[a], perm[b])))) for a,b in edges]
              for perm in permutations(range(p))]
    seen = set()
    for code in range(1 << len(edges)):
        if code in seen:
            continue
        chosen = list(bit_positions(code))
        seen.update(sum(1 << perm[j] for j in chosen) for perm in orders)
        yield [edges[j] for j in chosen]
    assert len(seen) == 1 << len(edges)

def link_edges(private, sites):
    # y=0, A=1,2,3, B=4,5, private vertices start at 6.
    edges = {(0, i) for i in range(1, 6)} | {(a,b) for a in (1,2,3) for b in (4,5)}
    edges.update((6+a,6+b) for a,b in private)
    edges.update((a, 6+i) for a,mask in enumerate(sites, 1) for i in bit_positions(mask))
    return edges

def census(p):
    k = 6+p
    best, sample = -1, None
    highest = []
    masks_a = [m for m in range(1 << p) if m.bit_count() <= 2]
    masks_b = [m for m in masks_a if m.bit_count() <= 1]
    rows_a = list(combinations_with_replacement(masks_a, 3))
    rows_b = list(combinations_with_replacement(masks_b, 2))
    graph_count = 0
    # Direct triangle enumeration in the full link: all three vertices
    # must be pairwise adjacent. Nonspecial vertices lie in at most 5.
    for private in private_graphs(p):
        graph_count += 1
        for a in rows_a:
            for b in rows_b:
                sites = a+b
                edges=link_edges(private,sites)
                neighbors=[0]*k
                for u,v in edges:
                    neighbors[u] |= 1<<v
                    neighbors[v] |= 1<<u
                if any(row.bit_count()>5 for row in neighbors):
                    continue
                counts = [0]*k
                for u,v in edges:
                    count=(neighbors[u]&neighbors[v]).bit_count()
                    counts[u]+=count
                    counts[v]+=count
                if any(s>10 for s in counts[1:]):continue
                assert counts[0]==12 and sum(counts)%6==0
                t=sum(counts)//6
                if t>best:
                    best=t;sample=sorted(edges);highest=[]
                if p==3 and t==best:highest.append((private,sites))
    return graph_count,best,sample,highest

if __name__=='__main__':
    table=[]
    for p in range(6):
        classes,t,sample,highest = census(p)
        assert t==[6,10,12,14,15,17][p]
        table.append(dict(p=p,private_graphs=classes,link_triangles=t,deficit=5*(6+p)-3*t,example=sample))
        print(p,classes,t,table[-1]['deficit'],flush=True)
    if json.loads(json.dumps(table)) != json.loads(Path(__file__).with_name('charge-extremal-links.json').read_text()):
        raise ValueError('local extremal links differ from the recorded census')
