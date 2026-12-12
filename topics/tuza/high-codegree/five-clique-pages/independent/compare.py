"""Optional post-verdict comparison of producer orbit table, including its literals."""
import json
import sys
from itertools import permutations, combinations
from pathlib import Path

vertices = tuple(range(5))
pairs = tuple(combinations(vertices, 2))
triples = tuple(combinations(vertices, 3))
edge_set = lambda t: set(combinations(t, 2))
mask = lambda t: sum(1 << v for v in t)
type_masks = [v for n in (3, 2) for v in range(32) if v.bit_count() == n]
ternary_weights = {v: 3**i for i, v in enumerate(type_masks)}
weights = [[ternary_weights[mask(p[v] for v in t)] for t in (*triples, *pairs)]
           for p in permutations(vertices)]

def explicit_reduction(contacts, witness):
    base, paid, assignments = witness
    used_edges = {e for i,e in enumerate(pairs) if base>>i&1}
    paid_edges = {e for i,e in enumerate(pairs) if paid>>i&1}
    packed = [t for t in triples if edge_set(t)<=used_edges]
    assert len(packed) == 2 and len(set.union(*(edge_set(t) for t in packed))) == 6
    assert set.union(*(edge_set(t) for t in packed)) == used_edges
    assert len(set(assignments.values())) == len(assignments)
    for edge_string, vertex in assignments.items():
        e = pairs[int(edge_string)]
        assert e not in used_edges and set(e)<=set(contacts[vertex])
        packed.append((*e,5+vertex))
        paid_edges.update((v,5+vertex) for v in e)
    occ = set.union(*(edge_set(t) for t in packed))
    assert len(occ) == 3*len(packed) and len(paid_edges) <= 2*len(packed)
    triangles = list(triples)
    for i, c in enumerate(contacts):
        triangles.extend((*e, i+5) for e in combinations(c,2))
    assert all(edge_set(t)&paid_edges for t in triangles if edge_set(t)&occ)
    assert all(e in paid_edges for e in occ if e[1]>=5)

def main():
    lines = Path(sys.argv[1]).read_text().splitlines()
    rows = {key:(size,bool(result)) for key,size,result
            in (tuple(map(int,line.split())) for line in lines)}
    count=passed=0
    with Path(sys.argv[2]).open() as f:
        for line in f:
            t, p, mult, cert = json.loads(line)
            v = [(t>>i)&1 for i in range(10)]+p
            key = min(sum(i*j for i,j in zip(w,v)) for w in weights)
            assert rows.pop(key) == (mult,cert is not None)
            if cert is not None:
                contacts = [e for e,n in zip(pairs,p) for _ in range(n)]
                contacts.extend(tr for i,tr in enumerate(triples) if t>>i&1)
                explicit_reduction(contacts, cert)
                passed+=1
            count+=1
    assert not rows
    print(count,'statuses and orbit sizes agree;',passed,'literal reductions passed')
if __name__=='__main__':
    main()
