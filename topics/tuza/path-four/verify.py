#!/usr/bin/env python3
"""Reproduce the proposed P4 local-reduction screen and its core checks.

Producer verification only. No independent-review or proof-assistant claim.
All private graph classes are generated from the full labelled universe.
"""
import argparse
from hashlib import sha256
from itertools import combinations,permutations,product
import json
from pathlib import Path
import platform
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent
COMMON=range(2,6)
PATH={(2,3),(3,4),(4,5)}
CORE=PATH|{(0,1)}|set(product((0,1),COMMON))

def boundary(vertices):return sum(1<<(v-2) for v in COMMON if v in vertices)

def singleton_core():
    link=PATH|{(1,v) for v in COMMON}
    result={}
    for size in range(3):
        for mm in combinations(sorted(link),size):
            used=[v for e in mm for v in e]
            if len(used)!=len(set(used)):continue
            for q in range(32):
                qq={1+i for i in range(5) if q>>i&1}
                if any(not set(e)&qq for e in link-set(mm)):continue
                state=16*boundary(used)+boundary(qq)
                result[state]=min(result.get(state,99),len(qq)-size)
    return result

def checked_core_templates():
    result=[]
    targets=[set(combinations(t,2)) for t in combinations(range(6),3)
             if set(combinations(t,2))<=CORE]
    for row in json.loads((HERE/'core-templates.json').read_text()):
        packing=[tuple(t) for t in row['packing']]
        cover=set(map(tuple,row['cover']))
        assert len(cover)==len(row['cover']) and cover<=CORE
        spent=[]
        for t in packing:
            assert len(set(t))==3 and tuple(sorted(t))==t
            spent.extend(combinations(t,2))
        assert len(spent)==len(set(spent)) and set(spent)<=CORE
        assert all(min(e)<2 or e in cover for e in spent)
        assert all(t&cover for t in targets)
        coordinates=[]
        for z in (0,1):
            used={v for v in COMMON if (z,v) in spent}
            covered={v for v in COMMON if (z,v) in cover}
            coordinates.append(16*boundary(used)+boundary(covered))
        cost=len(cover)-2*len(packing)
        assert coordinates==row['coordinates'] and cost==row['cost']
        result.append((*coordinates,cost))
    return result

def graph6(n,edges):
    bits=[int((a,b) in edges) for b in range(n) for a in range(b)]
    bits += [0]*((-len(bits))%6)
    return chr(63+n)+''.join(chr(63+sum(bits[k+j]<<(5-j) for j in range(6)))
                             for k in range(0,len(bits),6))

def private_graphs():
    result=[];coverage=[]
    for n in range(7):
        pairs=list(combinations(range(n),2));index={e:i for i,e in enumerate(pairs)}
        universe=set()
        for mask in range(1<<len(pairs)):
            degree=[0]*n
            for i,(a,b) in enumerate(pairs):
                if mask>>i&1:degree[a]+=1;degree[b]+=1
            if max(degree,default=0)<=4:universe.add(mask)
        expected=len(universe);classes=0
        while universe:
            mask=min(universe)
            edges={e for i,e in enumerate(pairs) if mask>>i&1}
            orbit={sum(1<<index[tuple(sorted((p[a],p[b])))] for a,b in edges)
                   for p in permutations(range(n))}
            assert orbit<=universe
            universe-=orbit
            result.append((n,graph6(n,edges)));classes+=1
        coverage.append({'private_order':n,'labelled_degree_at_most_four':expected,
                         'isomorphism_classes':classes})
    return result,coverage

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cxx',default='c++')
    ap.add_argument('--regenerate',action='store_true')
    ap.add_argument('--output',type=Path)
    args=ap.parse_args();started=time.monotonic()
    singles=singleton_core();pairs=checked_core_templates();graphs,coverage=private_graphs()
    lines=[f'{len(singles)} {len(pairs)} {len(graphs)}']
    lines += [f'{a} {b}' for a,b in sorted(singles.items())]
    lines += [' '.join(map(str,p)) for p in pairs]
    lines += [f'{n} {g}' for n,g in graphs]
    with tempfile.TemporaryDirectory(prefix='path-four-') as tmp:
        executable=Path(tmp)/'side-screen'
        subprocess.run([args.cxx,'-std=c++20','-O3',str(HERE/'side-screen.cpp'),'-o',str(executable)],
                       check=True,capture_output=True,text=True)
        run=subprocess.run([str(executable)],input='\n'.join(lines)+'\n',text=True,
                           capture_output=True,check=True)
    result=json.loads(run.stdout)
    assert result['failed_ordered_pairs']==0 and result['worst_deficit']<=0
    reference=HERE/'results.json'
    if args.regenerate:reference.write_text(json.dumps(result,indent=2)+'\n')
    else:assert result==json.loads(reference.read_text())
    summary={k:v for k,v in result.items() if k!='frontier_rows'}
    report={'date':'2026-12-02','status':'Producer replay passed. Independent agent-assisted review recorded in review/README.md',
            'claim':'P4 common-neighbor edge in a finite simple graph with Delta<=11 and maximum edge triangle-codegree<=4 forces an edge reduction',
            'summary':summary,'private_graph_coverage':coverage,
            'checks':'All14 core certificates checked directly; full labelled private graph universe enumerated; full raw side screen replayed; all1849 ordered maximal pairs checked',
            'python':platform.python_version(),
            'compiler':subprocess.check_output([args.cxx,'--version'],text=True).splitlines()[0],
            'source_sha256':{p.name:sha256(p.read_bytes()).hexdigest() for p in
                             (Path(__file__),HERE/'side-screen.cpp',HERE/'core-templates.json',reference)},
            'formal_verification':'None: no Lean or Rocq theorem checked',
            'elapsed_seconds':round(time.monotonic()-started,3)}
    if args.output:args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
