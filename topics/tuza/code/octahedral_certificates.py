#!/usr/bin/env python3
"""Search exact pair certificates for the finite residual orbit list.

Failure to find a certificate is not a proof of irreducibility. Successful
certificates are independently checkable against the explicit local graph.
"""
import argparse
import json
import random
from itertools import combinations
from pathlib import Path


def local_graph(row):
    # Centers x=0,u=1, opposite w=2, common C=3..6, private B=7..12.
    edges = [(0, i) for i in range(1, 7)]
    edges += [(1, c) for c in range(3, 7)]
    edges += [(2, c) for c in range(3, 7)]
    edges += [(c, d) for c in (3, 4) for d in (5, 6)]
    edges += [(1, 7+b) for b in range(6)]
    edges += [(7+b, 7+d) for b, d in row['private_edges']]
    edges += [(3+c, 7+b) for c, b in enumerate(row['contacts']) if b >= 0]
    return sorted(set(tuple(sorted(e)) for e in edges))


def search(edges, seed, attempts):
    n = 13
    index = {e:i for i,e in enumerate(edges)}
    es = set(edges)
    ts = [t for t in combinations(range(n), 3) if set(combinations(t, 2)) <= es]
    tm = [sum(1 << index[e] for e in combinations(t, 2)) for t in ts]
    target = [i for i,t in enumerate(ts) if 0 in t or 1 in t]
    outside = sum(1 << i for i,e in enumerate(edges) if 0 not in e and 1 not in e)
    rng = random.Random(seed)
    visited = set()
    calls = 0
    def cover(remaining, budget):
        nonlocal calls
        calls += 1
        if not remaining:
            return 0
        if budget <= 0:
            return None
        used = 0
        lower = 0
        for t in remaining:
            if not used & t:
                used |= t
                lower += 1
        if lower > budget:
            return None
        t = remaining[0]
        choices = []
        while t:
            e = t & -t
            t ^= e
            choices.append(e)
        choices.sort(key=lambda e:-sum(bool(e&r) for r in remaining))
        for e in choices:
            c = cover(tuple(r for r in remaining if not r&e), budget-1)
            if c is not None:
                return e | c
        return None
    for attempt in range(attempts):
        order = list(range(len(ts)))
        rng.shuffle(order)
        # Vary priority of triangles at centers; off-center triangles remain eligible.
        if attempt % 3:
            order.sort(key=lambda i:0 if i in target else 1)
        used = 0
        packing = []
        for i in order:
            if not used & tm[i]:
                used |= tm[i]
                packing.append(i)
        if used in visited:
            continue
        visited.add(used)
        forced = used & outside
        budget = 2*len(packing)-forced.bit_count()
        c = cover(tuple(tm[i] for i in target if not tm[i]&forced), budget)
        if c is not None:
            x = forced | c
            return {'packing':[ts[i] for i in packing],
                    'cover':[e for i,e in enumerate(edges) if x>>i&1],
                    'attempt':attempt,'packing_states_tried':len(visited),'cover_calls':calls}
    return {'not_found':True,'packing_states_tried':len(visited),'cover_calls':calls}


def check(edges, certificate):
    if certificate.get('not_found'):
        return
    es = set(edges)
    x = set(map(tuple,certificate['cover']))
    assert x <= es and len(x)<=2*len(certificate['packing'])
    used = set()
    for t in certificate['packing']:
        e = set(combinations(sorted(t),2))
        assert len(set(t))==3 and e<=es and not e&used
        used |= e
    assert all(e in x for e in used if 0 not in e and 1 not in e)
    assert all(set(combinations(t,2))&x for t in combinations(range(13),3)
               if (0 in t or 1 in t) and set(combinations(t,2))<=es)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('orbits',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--attempts',type=int,default=1000)
    a=p.parse_args()
    rows=json.loads(a.orbits.read_text())['orbits']
    result=[]
    for i,row in enumerate(rows):
        edges=local_graph(row)
        c=search(edges, i, a.attempts)
        check(edges,c)
        result.append(dict(orbit=i,private_graph6=row['private_graph6'],contacts=row['contacts'],edges=edges,**c))
        print(i,'not found' if c.get('not_found') else f"packing {len(c['packing'])} cover {len(c['cover'])}",flush=True)
        a.output.write_text(json.dumps({'attempts':a.attempts,'results':result},indent=2)+'\n')
