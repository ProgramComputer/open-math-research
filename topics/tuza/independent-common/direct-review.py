#!/usr/bin/env python3
"""Independent reconstruction and generic partial-spoke optimization.

No imports from check.py. Exact finite computation; no proof-assistant claim.
"""
import argparse
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent

def graph6(record):
    n=ord(record[0])-63
    assert 0<=n<=62 and len(record)==1+(n*(n-1)//2+5)//6
    ee=set();k=0
    for b in range(n):
        for a in range(b):
            if (ord(record[1+k//6])-63)>>(5-k%6)&1:ee.add((a,b))
            k+=1
    return n,ee

def all_matchings(n,edges):
    adjacent=[set() for _ in range(n)]
    for a,b in edges:adjacent[a].add(b);adjacent[b].add(a)
    def visit(available):
        if not available:
            yield ()
            return
        v=min(available);rest=available-{v}
        yield from visit(rest)
        for w in sorted(adjacent[v]&rest):
            for mm in visit(rest-{w}):yield ((min(v,w),max(v,w)),)+mm
    return list(visit(set(range(n))))

def reconstruct(reference):
    n,link=graph6(reference['link_graph6'])
    assert n==11 and link==set(map(tuple,reference['link_edges']))
    root=reference['root'];adj=[set() for _ in range(n)]
    for a,b in link:adj[a].add(b);adj[b].add(a)
    assert not any(adj[a]&adj[b] for a,b in link)
    common=sorted(adj[root]);private=sorted(set(range(n))-{root}-set(common))
    assert len(common)==4 and len(private)==6
    local={(0,1)};images=[]
    for z in (0,1):
        image={root:1-z}|{v:2+i for i,v in enumerate(common)}|{v:6+6*z+i for i,v in enumerate(private)}
        local|={tuple(sorted((image[a],image[b]))) for a,b in link}
        local|={tuple(sorted((z,image[v]))) for v in private+common}
        images.append(image)
    assert local==set(map(tuple,reference['local_edge_list']))
    local_adj=[set() for _ in range(18)]
    for a,b in local:local_adj[a].add(b);local_adj[b].add(a)
    for z,image in enumerate(images):
        inverse={v:k for k,v in image.items()}
        rooted_link={tuple(sorted((inverse[a],inverse[b]))) for a,b in local if a in local_adj[z] and b in local_adj[z]}
        assert rooted_link==link
    ts=[t for t in combinations(range(18),3) if set(combinations(t,2))<=local]
    assert all(set(t)&{0,1} for t in ts)
    codegrees={e:len(local_adj[e[0]]&local_adj[e[1]]) for e in local}
    assert max(map(len,local_adj))==11 and max(codegrees.values())==4
    assert all(not any(tuple(sorted((a,b))) in local for a,b in combinations(local_adj[u]&local_adj[v],2))
               for (u,v),c in codegrees.items() if c==4)
    spokes={e for e in local if set(e)&{0,1}}
    assert all(any(set(e)<=set(t) for t in ts) for e in spokes)
    # Independent least-available-vertex enumeration of the side matchings.
    vertices=private+common;index={v:i for i,v in enumerate(vertices)}
    side={tuple(sorted((index[a],index[b]))) for a,b in link if root not in (a,b)}
    mm=all_matchings(10,side)
    assert len(mm)==reference['side_matchings']==364
    avoided=[sum(all(c not in e for e in m) for m in mm) for c in range(6,10)]
    predicted=len(mm)**2-1+sum(k*k for k in avoided)
    zero=set();negative=False
    allq=[(mask,mask.bit_count()) for mask in range(1<<10)]
    for matching in mm:
        occupied=sum(1<<v for v in {v for e in matching for v in e})
        matching_set=set(matching)
        for q,size in allq:
            if size>len(matching):continue
            relevant=occupied&~q
            if any(e not in matching_set and ((1<<e[0]|1<<e[1])&relevant)
                   and not ((1<<e[0]|1<<e[1])&q) for e in side):continue
            if size<len(matching):negative=True
            elif relevant:zero.add((relevant>>6,q>>6))
    assert not negative and sorted(zero)==list(map(tuple,reference['zero_states']))
    return local,ts,spokes,predicted,avoided

def check_witness(result,edges,triangles,spokes):
    for row in result['cases']:
        packing=list(map(tuple,row['packing']));cover=set(map(tuple,row['cover']))
        assert len(cover)==len(row['cover']) and cover<=edges
        used=set()
        for t in packing:
            assert len(set(t))==3
            te=set(combinations(sorted(t),2));assert te<=edges and not te&used;used|=te
        marked=used&spokes
        assert marked and (used-spokes)<=cover
        assert all(not set(combinations(t,2))&marked or set(combinations(t,2))&cover for t in triangles)
        assert len(cover)-2*len(packing)==row['minimum_deficit']==1
        assert row['core_packed']==((0,1) in used)
        assert row['uv_selected']==((0,1) in cover)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cxx',default='c++')
    parser.add_argument('--output',type=Path,default=HERE/'direct-review-results.json')
    args=parser.parse_args();started=time.monotonic()
    reference=json.loads((HERE/'obstruction.json').read_text())
    edges,triangles,spokes,predicted,avoided=reconstruct(reference)
    text='18 '+str(len(edges))+'\n'+''.join(f'{a} {b}\n' for a,b in sorted(edges))
    with tempfile.TemporaryDirectory(prefix='independent-common-review-') as tmp:
        executable=Path(tmp)/'optimize'
        subprocess.run([args.cxx,'-std=c++17','-O3',str(HERE/'direct-review.cpp'),'-o',str(executable)],
                       check=True,capture_output=True,text=True)
        run=subprocess.run([str(executable)],input=text,text=True,capture_output=True,check=True)
    result=json.loads(run.stdout)
    assert result['nonempty_packings_checked']==predicted
    assert result['triangle_count']==len(triangles)==36
    check_witness(result,edges,triangles,spokes)
    assert all(row['minimum_deficit']==1 for row in result['cases'])
    result.update(date='2026-12-02',status='Independent generic optimization and reconstruction passed',
                  side_matching_count=364,side_matching_counts_avoiding_common_vertex=avoided,
                  side_zero_states_match=True,graph6_and_endpoint_links_reconstructed=True,
                  method='Enumerate every nonempty local triangle packing; force packed nonspokes selected; exact edge hitting set for all triangles incident to a packed endpoint spoke. No producer imports or side-state optimizer.',
                  scope='Arbitrary nonempty partial marked-spoke sets and arbitrary local packings checked by the generic optimization bridge. Induced-completion reduction reviewed on paper.',
                  formal_verification='None: no Lean or Rocq theorem checked',
                  source_sha256={p.name:sha256(p.read_bytes()).hexdigest() for p in
                                  (Path(__file__),HERE/'direct-review.cpp',HERE/'check.py',HERE/'obstruction.json',HERE/'README.md')},
                  elapsed_seconds=round(time.monotonic()-started,3))
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('source_sha256','cases')},indent=2))

if __name__=='__main__':main()
