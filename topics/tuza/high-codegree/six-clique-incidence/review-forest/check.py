#!/usr/bin/env python3
"""Independent K6 forest certificates and exact clique-only scope check."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations,permutations
import json
from pathlib import Path
import time

HERE=Path(__file__).resolve().parent
EDGES=tuple(combinations(range(6),2));INDEX={e:i for i,e in enumerate(EDGES)};FULL=32767
TRIPLES=tuple(combinations(range(6),3))
TRIANGLES=tuple(sum(1<<INDEX[e] for e in combinations(t,2)) for t in TRIPLES)
PACKING=((0,1,2),(0,4,5),(1,3,5),(2,3,4))
SHAPES=(('P5 + isolated vertex',((0,1),(1,2),(2,3),(3,4))),
        ('P4 + P2',((0,1),(1,2),(2,3),(4,5))),
        ('P3 + P3',((0,1),(1,2),(3,4),(4,5))))

def edge(a,b):return tuple(sorted((a,b)))
def mask(edges):return sum(1<<INDEX[e] for e in edges)
def relabel(m,p):return sum(1<<INDEX[edge(p[a],p[b])] for i,(a,b) in enumerate(EDGES) if m>>i&1)

def certificate(f,packing,selected):
    used=0
    for t in packing:
        bits=mask(combinations(sorted(t),2));assert not bits&used;used|=bits
    assert f and used&~f&~selected==0 and selected.bit_count()<=2*len(packing)
    assert all(t&selected for t in TRIANGLES if t&f)
    return used

def linear_forest(m):
    parent=list(range(6));degrees=[0]*6
    def root(v):
        while v!=parent[v]:v=parent[v]
        return v
    for i,(a,b) in enumerate(EDGES):
        if m>>i&1:
            degrees[a]+=1;degrees[b]+=1
            a,b=root(a),root(b)
            if a==b:return False
            parent[a]=b
    return max(degrees)<=2

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--output',type=Path)
    ap.add_argument('--compare-producer',type=Path,help='optional producer list of impossible free-edge masks')
    args=ap.parse_args();started=time.monotonic();perms=list(permutations(range(6)))
    used=0
    for t in PACKING:
        bits=mask(combinations(t,2));assert not used&bits;used|=bits
    assert used.bit_count()==12 and FULL^used==mask(((0,3),(1,4),(2,5)))
    transported=set();certificates=[]
    for name,edges in SHAPES:
        f=mask(edges);x=used&~f
        certificate(f,PACKING,x);assert f&x==0 and used&~x==f
        assert all(t&x for t in TRIANGLES)
        certificates.append({'shape':name,'marked':edges,'packing':PACKING,
                             'selected':[e for i,e in enumerate(EDGES) if x>>i&1]})
        for p in perms:
            new=relabel(f,p)
            if new not in transported:
                certificate(new,[tuple(p[v] for v in t) for t in PACKING],relabel(x,p));transported.add(new)
    forests={sum(1<<i for i in subset) for subset in combinations(range(15),4)
             if linear_forest(sum(1<<i for i in subset))}
    assert forests==transported and len(forests)==630
    good=[False]*32768
    for m in forests:good[m]=True
    for bit in range(15):
        for m in range(32768):
            if m>>bit&1:good[m]|=good[m^(1<<bit)]
    bad={m for m in range(32768) if not good[m]}
    assert len(bad)==1782 and all(m.bit_count()<=6 for m in bad)
    sharp=mask(combinations(range(4),2));assert sharp.bit_count()==6 and sharp in bad
    # Exact negative scope. For selected X, a markable unselected edge lies in
    # no triangle disjoint from X. A certificate on free U exists precisely
    # when nu(X union (U intersect safe(X))) >= ceil(|X|/2).
    nu=[0]*32768
    for m in range(1,32768):
        nu[m]=max((1+nu[m^t] for t in TRIANGLES if m&t==t),default=0)
    assert nu[FULL]==4
    candidates=[]
    for x in range(32768):
        if x.bit_count()>8:continue
        unsafe=0
        for t in TRIANGLES:
            if not t&x:unsafe|=t
        safe=FULL&~unsafe&~x
        if safe:candidates.append((x,safe,(x.bit_count()+1)//2))
    seen=set();representatives=[]
    for u in sorted(bad):
        if u in seen:continue
        orbit={relabel(u,p) for p in perms};assert orbit<=bad;seen|=orbit;representatives.append(u)
        assert not any(nu[x|(u&safe)]>=bound for x,safe,bound in candidates if u&safe)
    assert seen==bad
    if args.compare_producer:assert bad==set(map(int,args.compare_producer.read_text().split()))
    result={'status':'Independent forest certificates, threshold and clique-only scope check passed',
            'shape_certificates':certificates,'transported_four_edge_forests':len(forests),
            'all_free_edge_graphs':32768,'graphs_with_clique_only_certificate':sum(good),
            'graphs_without_clique_only_certificate':len(bad),
            'negative_isomorphism_classes':len(representatives),
            'negative_graphs_by_edge_count':dict(sorted(Counter(m.bit_count() for m in bad).items())),
            'selected_sets_checked_per_negative_class':len(candidates),
            'sharp_guaranteed_linear_forest_threshold':7,'six_edge_sharpness':'K4 plus two isolated vertices',
            'ambient_scope':'All finite simple graphs; marked clique edges have no exterior common neighbor. No degree or book bound.',
            'negative_scope':'Only reductions with packing and selected edges inside K6 and nonempty marked set contained in the declared free edges.',
            'formal_verification':'None: paper proof and exact finite check; no Lean or Rocq theorem',
            'source_sha256':{'check.py':sha256(Path(__file__).read_bytes()).hexdigest()},
            'elapsed_seconds':round(time.monotonic()-started,3)}
    if args.output:args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
