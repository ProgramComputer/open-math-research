"""Independent verification of explicit restriction groups and covering boxes.

No box search, heuristic, histogram failure estimate, or template optimization
is imported. Center permutations justify canonical sorting of box factors.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations,permutations,product
import json
from pathlib import Path

MISSING={(3,4),(3,5),(4,5),(3,6)}
CORE=[e for e in combinations(range(7),2) if e not in MISSING]
INDEX={e:1<<i for i,e in enumerate(CORE)}
TRIANGLES=[sum(INDEX[e] for e in combinations(t,2)) for t in combinations(range(7),3)
           if set(combinations(t,2))<=INDEX.keys()]
RIM=sum(INDEX[e] for e in CORE if e[0]>=3)

def need(ok,message):
    if not ok:raise RuntimeError(message)

@lru_cache(None)
def partition(mask):
    if mask==0:return ()
    first=mask&-mask
    for t in TRIANGLES:
        if t&first and t&mask==t:
            tail=partition(mask^t)
            if tail is not None:return (t,)+tail
    return None

def template(x,z):
    need(0<=x<1<<17 and 0<=z<1<<17,'template mask range')
    packing=partition(z)
    need(packing is not None,'core triangle decomposition')
    need(not(z&RIM&~x),'unselected spent tip edge')
    need(all(t&x for t in TRIANGLES),'uncovered block triangle')
    keys=[]
    for i in range(3):
        free=sum(1<<b for b in range(4) if not z&INDEX[i,3+b])
        required=sum(1<<b for b in range(4) if not x&INDEX[i,3+b])
        keys.append(16*free+required)
    return x.bit_count()-2*len(packing),keys

def check(prices,certificates):
    source={}
    removed=0
    for line in prices.read_text().splitlines():
        data=list(map(int,line.split()))
        if data[5]:removed+=1;continue
        need(len(data)==262,'price width')
        key=tuple(data[:5]);need(key not in source,'duplicate input site')
        source[key]=data[6:]
    # Independently derive the tip action, then reconstruct every maximal
    # profile from its literal site identity. No frozen row array is trusted.
    missing={(0,1),(0,2),(1,2),(0,3)}
    autos=[p for p in permutations(range(4))
           if {tuple(sorted((p[a],p[b]))) for a,b in missing}==missing]
    need(len(autos)==2,'tip group')
    actions=[]
    for p in autos:
        tr=[sum(1<<p[b] for b in range(4) if mask>>b&1) for mask in range(16)]
        actions.append([16*tr[f]+tr[q] for f in range(16) for q in range(16)])
    rows=[]
    for line in (certificates/'maximal-sites.txt').read_text().splitlines():
        g,a,b,c,d,h=map(int,line.split())
        need((g,a,b,c,d) in source and 0<=h<len(autos),'maximal site identity')
        row=source[g,a,b,c,d]
        rows.append(bytes(row[j]+8 for j in actions[h]))
    need(len(rows)==5898 and len(set(rows))==len(rows),'maximal row count/uniqueness')
    cores=[template(*row) for row in json.loads((certificates/'cores.json').read_text())]
    # Every center permutation preserves the core and marked block edges.
    # Hence an established box remains established after permuting factors.
    for p in permutations(range(3)):
        image=lambda v:p[v] if v<3 else v
        need({tuple(sorted((image(a),image(b)))) for a,b in CORE}==set(CORE),
             'center permutation is not a block automorphism')
    groups=[tuple(range(len(rows)))]
    restrictions={}
    group_definitions=json.loads((certificates/'groups.json').read_text())
    for parent,key,value in group_definitions:
        need(0<=parent<len(groups) and 0<=key<256 and -8<=value<=8,'group definition')
        tag=parent,key,value
        need(tag not in restrictions,'duplicate group restriction')
        sub=tuple(i for i in groups[parent] if rows[i][key]==value+8)
        need(0<len(sub)<len(groups[parent]),'group is not a nonempty proper restriction')
        restrictions[tag]=len(groups)
        groups.append(sub)
    @lru_cache(None)
    def counts(group,key):
        return Counter(rows[i][key]-8 for i in groups[group])
    @lru_cache(None)
    def values(group,key):
        return tuple(sorted(counts(group,key)))
    def child(group,key,value):
        vv=values(group,key)
        if len(vv)==1:
            need(vv[0]==value,'constant child value');return group
        need((group,key,value) in restrictions,'missing nonconstant group restriction')
        return restrictions[group,key,value]
    decisions={}
    for a,b,c,kind,index in json.loads((certificates/'decisions.json').read_text()):
        key=(a,b,c)
        need(key==tuple(sorted(key)) and all(0<=v<len(groups) for v in key),'canonical box')
        need(key not in decisions and kind in ('S','L') and 0<=index<len(cores),'decision identity')
        decisions[key]=kind,index
    need((0,0,0) in decisions,'root box missing')
    dependencies={};kinds=Counter();positive_cells=immediate_cells=0
    root_volume=len(rows)**3
    for box,(kind,index) in decisions.items():
        kinds[kind]+=1
        base,keys=cores[index]
        levels=[values(g,k) for g,k in zip(box,keys)]
        upper=base+sum(vv[-1] for vv in levels)
        volume=1
        for g in box:volume*=len(groups[g])
        if kind=='L':
            need(upper<=0,'invalid leaf upper bound')
            dependencies[box]=()
            continue
        need(upper>0,'redundant split is not the published split')
        children=set();partition_volume=0
        for choice in product(*levels):
            cell_volume=1
            for g,k,v in zip(box,keys,choice):cell_volume*=counts(g,k)[v]
            partition_volume+=cell_volume
            if base+sum(choice)<=0:
                immediate_cells+=1
            else:
                positive_cells+=1
                ids=tuple(child(g,k,v) for g,k,v in zip(box,keys,choice))
                canonical=tuple(sorted(ids))
                need(canonical in decisions,'unproved positive child box')
                need(cell_volume<volume,'nondecreasing dependency volume')
                children.add(canonical)
        need(partition_volume==volume,'coordinate partitions do not cover parent box')
        dependencies[box]=tuple(children)
    @lru_cache(None)
    def depth(box):
        return max((1+depth(c) for c in dependencies[box]),default=0)
    reached=set()
    def visit(box):
        if box in reached:return
        reached.add(box)
        for c in dependencies[box]:visit(c)
    visit((0,0,0))
    need(reached==set(decisions),'unreachable recorded decisions')
    need(len(decisions)==1421 and kinds['L']==920,'published decision counts')
    return dict(verdict='pass',retained_sites=len(source),removed_rows_present_in_price_input=removed,
        maximal_oriented_profiles=len(rows),ordered_triples_covered=root_volume,
        templates=len(cores),groups=len(groups),decisions=len(decisions),direct_leaves=kinds['L'],
        splits=kinds['S'],positive_coordinate_cells=positive_cells,
        immediately_covered_coordinate_cells=immediate_cells,maximum_dependency_depth=depth((0,0,0)),
        center_factor_sorting_justification='all six center permutations preserve the block',
        no_optimizer_or_failure_estimate_used=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('prices',type=Path)
    parser.add_argument('certificates',type=Path)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    result=check(args.prices,args.certificates)
    text=json.dumps(result,indent=2)+'\n'
    if args.output:args.output.write_text(text)
    print(text,end='')
if __name__=='__main__':main()
