"""Independently verify the two compact six-anchor certificates."""
import argparse
from collections import Counter,defaultdict
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
from house_geometry import Chamber,boundary,graph,neighbors


def check(root, source, checker):
    pairs=json.loads((root/'pairs.json').read_text());domain=json.loads(source.read_text());assert len(domain)==1587
    assert set(pairs)=={'1481','1586'}
    inputs=[]; counts=Counter(); rows=[]
    for key,sites in sorted(pairs.items()):
        idx=int(key);assert sites==domain[idx]
        geometry=Chamber(sites,4,0);assert geometry.options==[(10,15),(10,16),(11,15),(11,16)]
        anchors=sorted(geometry.link-{0,1});assert anchors==[2,6,10,11,15,16]
        old=graph(sites);assert old==geometry.base
        patterns=defaultdict(list)
        for line in (root/f'{key}.jsonl').open():
            r=json.loads(line);patterns[r['r']].append(r)
        assert set(patterns)==set(range(16))
        for m in range(16):
            H=old|{e for j,e in enumerate(geometry.options) if m>>j&1}
            old_triangles={boundary((c,a,b)) for c in (0,1,4) for a,b in combinations(neighbors(H,c),2) if tuple(sorted((a,b))) in H}
            sigs=[]
            for record in patterns[m]:
                tris=record['P']; selected={tuple(e) for e in record['X']}
                assert len(selected)==len(record['X']) and selected<=H and all(t&selected for t in old_triangles)
                used=set()
                for t in tris:
                    assert len(set(t))==len(t)==3 and set(t)&{0,1,4}
                    edges=boundary(t);assert edges<=H and not used&edges;used.update(edges)
                assert all(set(e)&{0,1,4} for e in used-selected)
                busy=sum(1<<j for j,a in enumerate(anchors) if tuple(sorted((4,a))) in used)
                paid=sum(1<<j for j,a in enumerate(anchors) if tuple(sorted((4,a))) in selected)
                deficit=len(selected)-2*len(tris)
                assert record['signature']==[busy,paid,deficit]
                sigs.append(f'{busy} {paid} {deficit}')
            degree=[len(neighbors(H,v)&geometry.link) for v in anchors]
            # The two additional old vertices have fixed link degrees, and no
            # new neighbor of the pivot can be adjacent to either old center.
            assert all(2<=len(neighbors(H,c)&geometry.link)<=5 for c in (0,1))
            inputs.extend([f'{idx} {m} {len(sigs)}',' '.join(map(str,degree)),*sigs]);counts[key]+=len(sigs)
    answer=subprocess.run([str(checker)],input='\n'.join(inputs)+'\n',text=True,capture_output=True)
    if answer.returncode:raise RuntimeError(answer.stderr)
    totals=defaultdict(Counter);observed=set()
    for line in answer.stdout.splitlines():
        idx,r,k,c,n,*matches=map(int,line.split());assert sum(matches)==c and (idx,r,k) not in observed
        observed.add((idx,r,k));totals[idx,k].update(dict(canonical=c,labelled=n))
        rows.append(dict(pair=idx,pattern=r,k=k,canonical=c,labelled=n,matching_sizes=matches))
    assert observed=={(int(i),r,k) for i in pairs for r in range(16) for k in range(4)}
    for i in pairs:assert sum(totals[int(i),k]['canonical'] for k in range(4))==2008577
    return dict(templates=dict(counts),by_pivot_count={str(i):[dict(totals[int(i),k]) for k in range(4)] for i in pairs},groups=rows)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('data',type=Path);p.add_argument('catalogue',type=Path);p.add_argument('--record',type=Path);p.add_argument('--cxx',default='c++');args=p.parse_args()
    if not __debug__:p.error('enable Python assertions')
    with TemporaryDirectory() as t:
        exe=Path(t)/'anchors';subprocess.run([args.cxx,'-std=c++20','-O3',str(Path(__file__).with_suffix('.cpp')),'-o',str(exe)],check=True)
        result=check(args.data,args.catalogue,exe)
    if args.record:args.record.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='groups'}))

if __name__=='__main__':main()
