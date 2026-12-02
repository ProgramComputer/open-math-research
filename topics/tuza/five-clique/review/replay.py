#!/usr/bin/env python3
"""Independent five-clique review: complete labelled universe and cover-first sides."""
import argparse
from hashlib import sha256
from itertools import combinations, permutations
import json
from pathlib import Path
import platform
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent


def private_classes():
    records=[];counts=[]
    for n in range(7):
        pairs=tuple(combinations(range(n),2));index={e:i for i,e in enumerate(pairs)}
        universe={m for m in range(1<<len(pairs))
                  if all(sum(m>>i&1 for i,e in enumerate(pairs) if v in e)<=4 for v in range(n))}
        remaining=set(universe);number=0
        while remaining:
            mask=min(remaining);ee=[e for i,e in enumerate(pairs) if mask>>i&1]
            orbit={sum(1<<index[tuple(sorted((p[a],p[b])))] for a,b in ee)
                   for p in permutations(range(n))}
            assert orbit<=remaining
            remaining-=orbit;number+=1;adj=[0]*n
            for a,b in ee:adj[a]|=1<<b;adj[b]|=1<<a
            records.append([n,*adj])
        counts.append({'private_order':n,'labelled_max_degree_four':len(universe),'classes':number})
    return records,counts


def check_unspiked_reduction():
    ee=set(combinations(range(5),2));f={(0,1),(0,2)}
    s=[(0,1,2),(0,3,4)];x={(0,3),(0,4),(1,2),(3,4)};used=set()
    for t in s:
        sides=set(combinations(t,2));assert sides<=ee and not used&sides
        used|=sides
    assert used-f<=x and len(x)<=2*len(s)
    assert all(not (set(combinations(t,2))&f) or set(combinations(t,2))&x
               for t in combinations(range(5),3))


def check_pair_template():
    ee=set(combinations(range(5),2))|{(0,5),(1,5)}
    s=[(0,1,4),(2,3,4)];x={(0,1),(2,3),(2,4),(3,4)};used=set()
    for t in s:
        edges=set(combinations(t,2));assert edges<=ee and not edges&used;used|=edges
    assert all(0 in e or 1 in e or e in x for e in used)
    assert len(x)==2*len(s)
    assert all(not ({0,1}&set(t)) or set(combinations(t,2))&x
               for t in combinations(range(6),3) if set(combinations(t,2))<=ee)
    assert {(v,c) for v in (0,1) for c in range(2,6)}&used=={(0,4),(1,4)}


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--report',type=Path);ap.add_argument('--cxx',default='c++');args=ap.parse_args()
    start=time.monotonic();records,counts=private_classes();check_unspiked_reduction();check_pair_template()
    with tempfile.TemporaryDirectory(prefix='five-clique-peer-') as tmp:
        tmp=Path(tmp);data=tmp/'private-classes.txt';binary=tmp/'cover-first'
        data.write_text(str(len(records))+'\n'+'\n'.join(' '.join(map(str,row)) for row in records)+'\n')
        subprocess.run([args.cxx,'-std=c++17','-O3',str(HERE/'cover_first.cpp'),'-o',str(binary)],check=True,capture_output=True,text=True)
        run=subprocess.run([str(binary),str(data)],check=True,capture_output=True,text=True)
    result=json.loads(run.stdout)
    assert result['admissible']==200088 and result['singleton_certificates']==194148
    assert result['residual_transfer_certificates']==5940 and result['worst_transfer_cost']<=0 and result['failed']==0
    report={'date':'2026-12-02','verdict':'independent cover-first enumeration and positive certificate checks passed',
            'counts':result,'labelled_private_graph_coverage':counts,'python':platform.python_version(),
            'elapsed_seconds':round(time.monotonic()-start,3),
            'independence':'Generates isomorphism classes directly from all labelled graphs; imports no producer, catalogue, or producer core data; checks a positive singleton or withheld-spoke transfer witness on every admissible side.',
            'formal_verification':'None: no Lean or Rocq proof checked',
            'sha256':{name:sha256((HERE/name).read_bytes()).hexdigest() for name in ['cover_first.cpp','replay.py']}}
    if args.report:args.report.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__=='__main__':main()
