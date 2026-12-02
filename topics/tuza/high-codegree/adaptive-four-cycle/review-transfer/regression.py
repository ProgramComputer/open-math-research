"""Optional exact replay of the old-method127 regression, offline/read-only."""
from collections import Counter
from itertools import combinations,permutations
import json
from pathlib import Path
import subprocess,tempfile

HERE=Path(__file__).resolve().parent
MISSING={(0,1),(1,2),(2,3),(0,3)}
BASE=(127,5,6,24,24)
PAIRS=list(combinations(range(5),2))
def need(b,s):
    if not b:raise RuntimeError(s)
def edge(a,b):return tuple(sorted((a,b)))

def run():
    autos=[p for p in permutations(range(4))
           if {edge(p[a],p[b]) for a,b in MISSING}==MISSING]
    sites=[(BASE[0],*(BASE[1+p[b]] for b in range(4))) for p in autos]
    with tempfile.TemporaryDirectory(prefix='adaptive127-regression-') as temp:
        temp=Path(temp);bins={}
        for name,source in [('local','local.cpp'),('core','regression-core.cpp')]:
            binary=temp/name
            subprocess.run(['c++','-std=c++20','-O3',str(HERE/source),'-o',str(binary)],check=True)
            bins[name]=binary
        source=''.join(' '.join(map(str,site))+'\n' for site in sites)
        results={}
        for label,flag in [('old','--generate-old'),('augmented','--generate')]:
            p=subprocess.run([str(bins['local']),flag],input=source,text=True,capture_output=True,check=True)
            rows=[list(map(int,line.split()))[6:] for line in p.stdout.splitlines()]
            p=subprocess.run([str(bins['core'])],input=''.join(' '.join(map(str,row))+'\n' for row in rows),
                             text=True,capture_output=True,check=True)
            lines=[list(map(int,line.split())) for line in p.stdout.splitlines()]
            need(lines[0][:3]==[320,23320,5036522],'full core census')
            results[label]=dict(packing_masks=320,covers=23320,compatible_core_pairs=5036522,
                distinct_role_triples=lines[0][3],uniform_tip_average_numerator=lines[0][4],
                uniform_tip_average_denominator=8,maximum_adaptive_deficit=max(r[2] for r in lines[1:]),
                failing_orientations=[r[:3] for r in lines[1:] if r[2]>0])
        need(results['old']['failing_orientations']==[[0,0,1],[0,2,1],[2,0,1],[2,2,1]],'old failures')
        need(results['old']['uniform_tip_average_numerator']==8,'old uniform average')
        need(not results['augmented']['failing_orientations'] and
             results['augmented']['uniform_tip_average_numerator']==4,'augmented regression')
    graph=set(combinations(range(7),2))-{(3+a,3+b) for a,b in MISSING}
    for i in range(3):
        pos=list(range(7+5*i,12+5*i))
        graph|={edge(i,p) for p in pos}
        graph|={edge(3+b,pos[p]) for b in range(4) for p in range(5) if BASE[1+b]>>p&1}
        graph|={edge(pos[a],pos[b]) for j,(a,b) in enumerate(PAIRS) if BASE[0]>>j&1}
    added={(10,15),(16,20),(11,21)};graph|=added
    adjacency=[set() for _ in range(22)]
    for a,b in graph:adjacency[a].add(b);adjacency[b].add(a)
    codegrees=Counter(len(adjacency[a]&adjacency[b]) for a,b in graph)
    need(max(map(len,adjacency))==11 and min(codegrees)==2 and max(codegrees)==5,'completion bounds')
    # An explicit ordinary singleton at tip3 shows that this completion is
    # not an irreducible counterexample. Check its ambient marked triangles.
    matching=[(0,1),(2,5),(7,9),(12,14),(17,19)]
    packing=[(3,a,b) for a,b in matching]
    selected=set(matching)|{edge(3,v) for v in (0,1,2)}
    marked={edge(3,v) for v in adjacency[3]};used=set()
    for triangle in packing:
        boundary={edge(a,b) for a,b in combinations(triangle,2)}
        need(boundary<=graph and not boundary&used,'regression singleton packing');used|=boundary
    need(used-marked<=selected,'regression singleton spent edge')
    for a,b in combinations(sorted(adjacency[3]),2):
        if edge(a,b) in graph:need({edge(3,a),edge(3,b),edge(a,b)}&selected,'regression singleton coverage')
    need(len(selected)-2*len(packing)==-2,'regression singleton cost')
    results['completion']=dict(vertices=22,edges=len(graph),maximum_degree=11,
        codegree_histogram=dict(sorted(codegrees.items())),added_cross_edges=sorted(added),
        explicit_tip3_singleton_deficit=-2,
        interpretation='bounded old-method regression; graph has a separate singleton reduction')
    results['site']=BASE
    return results

if __name__=='__main__':print(json.dumps(run(),indent=2))
