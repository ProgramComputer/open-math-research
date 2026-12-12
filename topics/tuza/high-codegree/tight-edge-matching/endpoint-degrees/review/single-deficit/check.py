"""Check the order-eleven one-deficit triangle profile as a pair of finite extensions."""
from collections import Counter, defaultdict
from itertools import combinations, product
import json
from pathlib import Path

def boundary(vs):
    return set(combinations(sorted(vs), 2))

def subsets(mask, d):
    chosen = [j for j in range(6) if mask & (1 << j)]
    for subset in combinations(chosen, d):
        yield sum(1 << v for v in subset)

def outside_graphs():
    out = defaultdict(list)
    edges = list(combinations(range(6), 2))
    for m in range(1 << len(edges)):
        adj = [0] * 6
        for j,(a,b) in enumerate(edges):
            if m & (1<<j):
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        out[tuple(n.bit_count() for n in adj)].append(tuple(adj))
    return out

def trace(adj):
    return [sum((adj[u] & n).bit_count() for u in range(len(adj)) if n & (1<<u))//2 for n in adj]

def examine(name, interior, choices):
    adj = [0]*11
    def join(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    for i in range(1,5):
        join(0,i)
    for a,b in interior:
        join(a,b)
    need = [5-adj[j].bit_count() for j in range(1,5)]
    counter = Counter()
    witness = None
    for rows in product(*(subsets(63,d) for d in need)):
        counter['labelled_incidence_matrices'] += 1
        col = [sum(1 << i for i in range(4) if rows[i] & (1<<j)) for j in range(6)]
        # Use only a sorted column list. Relabelling the six outside vertices
        # sorts any incidence matrix. Also enumerate every labelled outside graph.
        if col != sorted(col):
            continue
        counter['sorted_incidence_matrices'] += 1
        degrees = tuple(5-c.bit_count() for c in col)
        for outer in choices[degrees]:
            counter['degree_compatible_extensions'] += 1
            full = adj.copy()
            for i,row in enumerate(rows,1):
                full[i] |= row << 5
            for j,c in enumerate(col,5):
                full[j] = (c<<1) | (outer[j-5]<<5)
            assert [x.bit_count() for x in full] == [4]+[5]*10
            profile = trace(full)
            if profile == [4]+[5]*10:
                counter['solutions'] += 1
                if witness is None:
                    witness = [(a,b) for a,b in combinations(range(11),2) if full[a]>>b & 1]
    return {'shape':name, 'counts':dict(counter),'witness':witness}

if __name__=='__main__':
    ext=outside_graphs()
    assert sum(map(len,ext.values()))==32768
    data=[examine('cycle',[(1,2),(2,3),(3,4),(1,4)],ext),
          examine('paw',[(1,2),(1,3),(2,3),(1,4)],ext)]
    if data != json.loads(Path(__file__).with_name('result.json').read_text()):
        raise ValueError('reconstructed extensions differ from the recorded census')
    if any(row['witness'] is not None or row['counts'].get('solutions', 0) for row in data):
        raise ValueError('found a graph with the excluded triangle profile')
    print(json.dumps(data,indent=2))
