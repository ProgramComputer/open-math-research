#!/usr/bin/env python3
"""Independent star reduction audit; imports no producer modules."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations,permutations,product
import json
from pathlib import Path
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent
PACKAGE=HERE.parent/'star'
CENTERS=range(3)
LEAVES=range(3,6)
CORE=frozenset(combinations(CENTERS,2))|frozenset(product(CENTERS,LEAVES))
TRIANGLES=[t for t in combinations(range(6),3) if set(combinations(t,2))<=CORE]

def validate(packing,cover,marked):
    used=[]
    assert len(set(cover))==len(cover) and set(cover)<=CORE
    for t in packing:
        assert len(set(t))==3
        te=set(combinations(sorted(t),2))
        assert te<=CORE
        used.extend(te)
    assert len(set(used))==len(used)
    assert all(set(e)&marked or e in cover for e in used)
    assert all(not set(t)&marked or set(combinations(t,2))&set(cover) for t in TRIANGLES)
    coords=[]
    for z in sorted(marked):
        spent=sum(1<<(t-3) for t in LEAVES if (z,t) in used)
        covered=sum(1<<(t-3) for t in LEAVES if (z,t) in cover)
        coords.append(8*spent+covered)
    return tuple(coords),len(cover)-2*len(packing)

def singleton_table():
    choices={}
    for mask in range(1<<len(TRIANGLES)):
        packing=[t for i,t in enumerate(TRIANGLES) if mask>>i&1]
        used=[e for t in packing for e in combinations(t,2)]
        if len(set(used))==len(used):choices[frozenset(used)]=packing
    costs={};ee=sorted(CORE)
    for mask in range(1<<len(ee)):
        cover={e for i,e in enumerate(ee) if mask>>i&1}
        if any(0 in t and not set(combinations(t,2))&cover for t in TRIANGLES):continue
        for used,packing in choices.items():
            if any(0 not in e and e not in cover for e in used):continue
            coord,cost=validate(packing,cover,{0})
            costs[coord[0]]=min(costs.get(coord[0],99),cost)
    return sorted(costs.items())

def expanded(templates,size):
    best={};marked=set(range(size))
    for row in templates:
        for centers in permutations(range(3)):
            if {centers[z] for z in marked}!=marked:continue
            for leaves in permutations(range(3,6)):
                image=centers+leaves
                packing=[tuple(sorted(image[v] for v in t)) for t in row['packing']]
                cover=sorted({tuple(sorted(image[v] for v in e)) for e in row['cover']})
                coords,cost=validate(packing,cover,marked)
                if cost<best.get(coords,{'cost':99})['cost']:
                    best[coords]={'cost':cost,'packing':packing,'cover':cover}
    return best

def empty_contact():
    deleted={(0,1),(0,2),(1,2),(0,3)}
    packing=[(0,1,5),(0,2,3),(1,2,4)]
    cover={(0,1),(0,5),(1,4),(1,5),(2,3),(2,4)}
    used=[e for t in packing for e in combinations(t,2)]
    assert len(set(used))==len(used) and len(cover)==2*len(packing)
    assert set(used)<=deleted|cover
    assert all(not set(combinations(t,2))&deleted or set(combinations(t,2))&cover for t in TRIANGLES)
    return {'deleted_edges':sorted(deleted),'packing':packing,'cover':sorted(cover)}

def private_graphs():
    result=[];coverage=[]
    for n in range(7):
        ee=list(combinations(range(n),2));index={e:i for i,e in enumerate(ee)}
        universe=set()
        for mask in range(1<<len(ee)):
            degree=[0]*n
            for i,(a,b) in enumerate(ee):
                if mask>>i&1:degree[a]+=1;degree[b]+=1
            if all(d<=4 for d in degree):universe.add(mask)
        total=len(universe);classes=0
        while universe:
            mask=min(universe);edges={e for i,e in enumerate(ee) if mask>>i&1}
            orbit={sum(1<<index[tuple(sorted((p[a],p[b])))] for a,b in edges)
                   for p in permutations(range(n))}
            assert orbit<=universe
            universe-=orbit;classes+=1;adj=[0]*n
            for a,b in edges:adj[a]|=1<<b;adj[b]|=1<<a
            result.append([n,*adj])
        coverage.append({'order':n,'labelled_graphs':total,'classes':classes})
    return result,coverage

def side_witness(row,coordinate):
    n=row['n'];internal=set(map(tuple,row['edges']))
    original=internal|{(v,n+t) for t,mask in enumerate(row['contacts'])
                       for v in range(n) if mask>>v&1}
    variants={frozenset():()}
    for t in combinations(range(n),3):
        te=frozenset(combinations(t,2))
        if not te<=internal:continue
        for used,pp in list(variants.items()):
            if not te&used:variants.setdefault(used|te,pp+(t,))
    target=row['profile'][coordinate];spent,covered=divmod(coordinate,8)
    for removed,packing in variants.items():
        edges=sorted(original-removed)
        incidence=[0]*(n+3)
        for i,(a,b) in enumerate(edges):incidence[a]|=1<<i;incidence[b]|=1<<i
        @lru_cache(None)
        def cover(mask):
            if not mask:return ()
            a,b=edges[(mask&-mask).bit_length()-1]
            choices=[]
            for v in (a,b):
                if v<n:
                    rest=cover(mask&~incidence[v])
                    if rest is not None:choices.append((v,)+rest)
            return min(choices,key=len) if choices else None
        def match(available,mm,used):
            if not available:
                mask=((1<<len(edges))-1)&~used
                for t in range(3):
                    if covered>>t&1:mask&=~incidence[n+t]
                q=cover(mask)
                if q is not None and len(packing)+len(q)-len(mm)==target:
                    return packing,tuple(mm),q
                return None
            v=min(available);rest=available-{v}
            if v>=n and spent>>(v-n)&1:return match(rest,mm,used)
            for i,(a,b) in enumerate(edges):
                if v not in (a,b):continue
                w=b if v==a else a
                if w not in rest or (w>=n and spent>>(w-n)&1):continue
                found=match(rest-{w},mm+[(a,b)],used|(1<<i))
                if found is not None:return found
            return match(rest,mm,used)
        found=match(set(range(n+3)),[],0)
        if found is not None:return found
    raise AssertionError(('no independently reconstructed witness',row,coordinate))

def assembled(rows,indices,template,coordinates,witness_cache):
    packing=list(template['packing']);cover=list(template['cover']);edges=set(CORE);start=6
    for z,(i,coordinate) in enumerate(zip(indices,coordinates)):
        row=rows[i];n=row['n'];key=(i,coordinate)
        if key not in witness_cache:witness_cache[key]=side_witness(row,coordinate)
        pp,mm,qq=witness_cache[key]
        image={v:start+v for v in range(n)}|{n+t:3+t for t in range(3)}
        internal=set(map(tuple,row['edges']))
        raw=internal|{(v,n+t) for t,mask in enumerate(row['contacts'])
                      for v in range(n) if mask>>v&1}
        edges|={tuple(sorted((image[a],image[b]))) for a,b in raw}
        edges|={(z,start+v) for v in range(n)}
        packing.extend(tuple(image[v] for v in t) for t in pp)
        packing.extend((z,image[a],image[b]) for a,b in mm)
        cover.extend(tuple(sorted((image[a],image[b]))) for t in pp for a,b in combinations(t,2))
        cover.extend(tuple(sorted((image[a],image[b]))) for a,b in mm)
        cover.extend((z,image[v]) for v in qq)
        start+=n
    assert len(set(cover))==len(cover) and set(cover)<=edges
    assert len(cover)<=2*len(packing)
    used=set();marked=set(range(len(indices)))
    for t in packing:
        assert len(set(t))==3
        te=set(combinations(sorted(t),2));assert te<=edges and not te&used;used|=te
    assert all(set(e)&marked or e in cover for e in used)
    adjacency=[set() for _ in range(start)]
    for a,b in edges:adjacency[a].add(b);adjacency[b].add(a)
    for z in marked:
        for a,b in combinations(sorted(adjacency[z]),2):
            if b in adjacency[a]:assert set(combinations(sorted((z,a,b)),2))&set(cover)
    return len(packing),len(cover)

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--cxx',default='c++')
    ap.add_argument('--report',type=Path,default=HERE/'star-independent-results.json')
    args=ap.parse_args();started=time.monotonic()
    zero=empty_contact();families=json.loads((PACKAGE/'core-families.json').read_text())
    single=singleton_table();pairs=expanded(families['pair'],2);triples=expanded(families['triple'],3)
    graphs,coverage=private_graphs()
    lines=[[len(single),len(pairs),len(triples),len(graphs)],*single,
           *[(*k,r['cost']) for k,r in sorted(pairs.items())],
           *[(*k,r['cost']) for k,r in sorted(triples.items())],*graphs]
    data=''.join(' '.join(map(str,r))+'\n' for r in lines)
    with tempfile.TemporaryDirectory(prefix='star-independent-') as tmp:
        binary=Path(tmp)/'check'
        subprocess.run([args.cxx,'-std=c++20','-O3',str(HERE/'star-matching-enumerator.cpp'),'-o',str(binary)],
                       check=True,capture_output=True,text=True)
        run=subprocess.run([str(binary)],input=data,text=True,capture_output=True,check=True)
    result=json.loads(run.stdout);rows=result.pop('frontier_rows')
    assert result==json.loads((PACKAGE/'results.json').read_text())
    witness_cache={};pair_checks=triple_checks=0;sizes=Counter();bad=[set() for _ in rows]
    for a in range(len(rows)):
        for b in range(a+1):
            chosen=next(((k,r) for k,r in sorted(pairs.items())
                         if r['cost']+rows[a]['profile'][k[0]]+rows[b]['profile'][k[1]]<=0),None)
            if chosen is None:bad[a].add(b);bad[b].add(a);continue
            k,r=chosen;sizes[assembled(rows,(a,b),r,k,witness_cache)]+=1;pair_checks+=1
    for a in range(len(rows)):
        for b in sorted(bad[a]):
            if b>a:continue
            for c in sorted(bad[b]):
                if c>b or c not in bad[a]:continue
                chosen=next(((k,r) for k,r in sorted(triples.items()) if r['cost']+
                             rows[a]['profile'][k[0]]+rows[b]['profile'][k[1]]+rows[c]['profile'][k[2]]<=0),None)
                assert chosen is not None
                k,r=chosen;sizes[assembled(rows,(a,b,c),r,k,witness_cache)]+=1;triple_checks+=1
    assert pair_checks+result['residual_pairs']==len(rows)*(len(rows)+1)//2
    assert triple_checks==result['pairwise_uncovered_triples']==36
    report={'date':'2026-12-02','status':'Independent full matching-first star check passed',
            'method':'Independent labelled private-graph coverage; matching-first raw profiles with exact private covers and every private triangle packing; fresh Python positive witness reconstruction',
            'summary':result,'private_graph_coverage':coverage,'zero_contact_certificate':zero,
            'positive_pair_certificates_replayed':pair_checks,'positive_triple_certificates_replayed':triple_checks,
            'side_coordinate_witnesses_reconstructed':len(witness_cache),
            'packing_cover_size_histogram':{str(k):v for k,v in sorted(sizes.items())},
            'source_sha256':{p.name:sha256(p.read_bytes()).hexdigest() for p in
                             (Path(__file__),HERE/'star-matching-enumerator.cpp',PACKAGE/'core-families.json')},
            'formal_verification':'None: no Lean or Rocq theorem checked',
            'scope':'Finite calculations and all needed positive pair/triple certificates checked; ambient saturation/component arguments reviewed on paper.',
            'elapsed_seconds':round(time.monotonic()-started,3)}
    args.report.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))

if __name__=='__main__':main()
