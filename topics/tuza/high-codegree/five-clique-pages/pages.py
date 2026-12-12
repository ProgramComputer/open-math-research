"""Classify clique-and-page reductions of all pair/triple contact patterns of a five-clique."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import json

vertices = range(5)
pairs = list(combinations(vertices, 2))
triples = list(combinations(vertices, 3))
edge_bits = [sum(1 << i for i,p in enumerate(pairs) if set(p) <= set(t)) for t in triples]
all_edges = (1 << 10) - 1
covers = [em | (1 << pairs.index(tuple(v for v in vertices if v not in t)))
          for t, em in zip(triples, edge_bits)]
packings = [(a | b) for a,b in combinations(edge_bits, 2) if not a & b]
assert len(packings) == 15 and len(covers) == 10

def subsets(mask):
    s = mask
    while True:
        yield s
        if s == 0:
            break
        s = (s - 1) & mask

def bit_indices(mask):
    return [j for j in range(mask.bit_length()) if mask >> j & 1]

def matching(edges, forced, incidence):
    """The mandatory exterior vertices inject into distinct packed page edges."""
    if len(forced) != len(edges):
        return None
    match = {}
    def add(v, visited):
        for e in edges:
            if e in visited or not (incidence[v] >> e & 1):
                continue
            visited.add(e)
            if e not in match or add(match[e], visited):
                match[e] = v
                return True
        return False
    return match if all(add(v,set()) for v in forced) else None

def find(contact_sets, private):
    for base in packings:
        for cover in covers:
            if base & ~cover & private:
                continue
            for more in subsets(all_edges ^ base):
                used_unbought = (base | more) & ~cover
                forced = [i for i,edges in enumerate(contact_sets) if edges & used_unbought]
                if len(forced) != more.bit_count():
                    continue
                marks = matching(bit_indices(more), forced, contact_sets)
                if marks is not None:
                    return base, cover, marks
    return None

def check_witness(contact_sets, witness):
    base, cover, marks = witness
    assert base in packings and cover in covers and not any(base >> e & 1 for e in marks)
    assert len(marks.values()) == len(set(marks.values()))
    assert all(contact_sets[v] >> e & 1 for e,v in marks.items())
    paid_spokes = {(v,c) for e,v in marks.items() for c in pairs[e]}
    used = base | sum(1<<e for e in marks)
    for i,cs in enumerate(contact_sets):
        for e in bit_indices(cs & used & ~cover):
            assert any((i, c) in paid_spokes for c in pairs[e])

def actions():
    return [(tuple(pairs.index(tuple(sorted(p[v] for v in e))) for e in pairs),
             tuple(triples.index(tuple(sorted(p[v] for v in t))) for t in triples))
            for p in permutations(vertices)]

def arrangements():
    """Canonicalize patterns by first fixing the set of exterior triples."""
    sym = actions()
    seen_triples = set()
    for tr in range(1024):
        if tr in seen_triples:
            continue
        active = bit_indices(tr)
        orbit = [(sum(1<<at[i] for i in active), ap) for ap,at in sym]
        seen_triples.update(k for k,_ in orbit)
        stab = [p for k,p in orbit if k == tr]
        capacities = [2-sum(bool(edge_bits[j] >> i & 1) for j in active) for i in range(10)]
        if min(capacities) < 0:
            continue
        seen_pairs = set()
        degrees_tr = [sum(v in triples[j] for j in active) for v in vertices]
        for ps in product(*(range(c+1) for c in capacities)):
            if ps in seen_pairs:
                continue
            if any(degrees_tr[v] + sum(c for e,c in zip(pairs,ps) if v in e) > 7 for v in vertices):
                continue
            pair_orbit = {tuple(ps[j] for j in p) for p in stab}
            seen_pairs.update(pair_orbit)
            yield tr, ps, len(pair_orbit)*len(set(k for k,_ in orbit))

def main():
    counts = Counter()
    by_triples = defaultdict(Counter)
    histogram = Counter()
    with Path('classes.jsonl').open('w') as f:
        for tr, ps, mult in arrangements():
            cs = [1<<e for e,c in enumerate(ps) for _ in range(c)] + [edge_bits[i] for i in bit_indices(tr)]
            private = sum(1<<e for e,c in enumerate(ps) if c)
            witness = find(cs, private)
            if witness is not None:
                check_witness(cs,witness)
            if tr == 0:
                clean = [set(e) for e,c in zip(pairs,ps) if not c]
                assert bool(witness) == any(a & b for a,b in combinations(clean,2))
            status = 'covered' if witness else 'uncovered'
            counts[status] += 1
            counts[status+' labeled'] += mult
            by_triples[tr.bit_count()][status] += 1
            if witness:
                histogram[len(witness[2])] += 1
            f.write(json.dumps([tr,ps,mult,witness],separators=(',',':'))+'\n')
    summary = {'counts':counts,'by_triple_contacts':dict(by_triples),'displayed_pages':histogram}
    print(json.dumps(summary,sort_keys=True,indent=2))
if __name__ == '__main__':
    main()
