#!/usr/bin/env python3
"""Read-only exact replay of the selected three-center positive witnesses.

Python standard library only. No solver, search program, or external catalogue.
The separate producer establishes coverage of all chosen-angle compatible models.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import time

HERE=Path(__file__).resolve().parent
CENTERS=frozenset((0,1,2))
GROUP={(0,1):(3,4,5),(0,2):(6,7,8),(1,2):(9,10,11)}
LINKS=('J?B@xzoyEo?','J?bFF`wN?{?')
ROOTS=((0,5),(0,4))
def edge(a,b):return tuple(sorted((a,b)))
def require(ok,message):
    if not ok:raise ValueError(message)

def decode_graph6(record):
    values=[ord(c)-63 for c in record];n=values[0]
    require(0<=n<=62 and len(values)==1+(n*(n-1)//2+5)//6,'bad graph6')
    adj=[set() for _ in range(n)];k=0
    for b in range(n):
        for a in range(b):
            if values[1+k//6]>>(5-k%6)&1:adj[a].add(b);adj[b].add(a)
            k+=1
    return adj

def rooted_isomorphic(source,target,a,b):
    if len(source)!=len(target):return False
    mapping={0:a,1:b};used={a,b};n=len(source)
    if len(used)!=2 or (1 in source[0])!=(b in target[a]):return False
    def visit():
        if len(mapping)==n:return True
        best=None;choices=None
        for v in range(n):
            if v in mapping:continue
            possible=[w for w in range(n) if w not in used and len(source[v])==len(target[w]) and
                      all((u in source[v])==(t in target[w]) for u,t in mapping.items())]
            if not possible:return False
            if choices is None or len(possible)<len(choices):best,choices=v,possible
        for w in choices:
            mapping[best]=w;used.add(w)
            if visit():return True
            used.remove(w);del mapping[best]
        return False
    return visit()

def center_link(side):
    adj=[set() for _ in range(11)]
    fixed=[(0,1)]+[(0,2+i) for i in range(3)]+[(1,5+i) for i in range(3)]
    for a,b in fixed+[(2+a,2+b) for a,b in side]:adj[a].add(b);adj[b].add(a)
    return adj

def assemble(sides,triple):
    ee=set(combinations(range(3),2))
    for pair,group in GROUP.items():ee|={edge(c,t) for c in pair for t in group}
    for c,i in enumerate(triple):
        other=sorted(CENTERS-{c});tips=GROUP[edge(c,other[0])]+GROUP[edge(c,other[1])]
        rename={**dict(enumerate(tips)),**{6+j:12+3*c+j for j in range(3)}}
        ee|={edge(rename[a],rename[b]) for a,b in sides[i]}
        ee|={(c,12+3*c+j) for j in range(3)}
    adj=[set() for _ in range(21)]
    for a,b in ee:adj[a].add(b);adj[b].add(a)
    for c in CENTERS:
        require(len(adj[c])==11,'center degree differs from eleven')
        require(all(len(adj[v]&adj[c])==4 for v in adj[c]),'center link is not four-regular')
        require(all(not(adj[a]&adj[b]&adj[c]) for a,b in combinations(adj[c],2) if b in adj[a]),
                'center link is not triangle-free')
    return ee,adj

def check_witness(ee,adj,packing,cover):
    cover=[tuple(e) for e in cover];require(len(cover)==len(set(cover)),'duplicate selected edge')
    cover=set(cover);require(cover<=ee,'selected edge is absent')
    require(packing and len(cover)<=2*len(packing),'empty packing or positive deficit')
    used=set()
    for t in packing:
        require(len(t)==len(set(t))==3,'invalid packed vertex triple')
        te=set(combinations(sorted(t),2));require(te<=ee and not te&used,'absent or overlapping triangle');used|=te
    marked={e for e in ee if set(e)&CENTERS}
    require(len(marked)==30,'wrong number of fully marked center edges')
    require(used-marked<=cover,'spent edge outside all marked spokes is not selected')
    # This is full-star coverage, not merely coverage at the spent spokes.
    for c in CENTERS:
        for a,b in combinations(sorted(adj[c]),2):
            if edge(a,b) in ee:
                require(bool({edge(c,a),edge(c,b),edge(a,b)}&cover),'uncovered triangle at a fully marked spoke')
    membership={v:{c for c in CENTERS if v in adj[c]} for v in range(3,21)}
    extra={edge(a,b) for a,b in combinations(range(3,21),2)
           if edge(a,b) not in ee and not membership[a]&membership[b]}
    require(len(extra)==54,'wrong invisible-extra-edge count')
    upper=ee|extra
    for t in combinations(range(21),3):
        te=set(combinations(t,2))
        if te<=upper and te&marked:require(bool(te&cover),'uncovered marked triangle after all hidden edges were added')
    return len(cover)-2*len(packing)

def main():
    start=time.monotonic();sides=json.loads((HERE/'model-sides.json').read_text())
    data=json.loads((HERE/'positive-witnesses.json').read_text())
    require(data['schema']=='sparse-regular-three-center-positive-v1','wrong schema')
    require(data['centers']==[0,1,2] and data['chosen_angles']==[[0,0,5],[1,0,4]],'changed interface')
    require(data['pair_tip_groups']=={','.join(map(str,k)):list(v) for k,v in GROUP.items()},'changed tip labelling')
    require(data['private_groups']==[[12,13,14],[15,16,17],[18,19,20]],'changed private labelling')
    require(len(sides)==123,'wrong side count')
    for side in sides:
        require(len(side)==len({tuple(e) for e in side}) and all(0<=a<b<9 for a,b in side),'invalid side graph')
    targets=[decode_graph6(code) for code in LINKS];angle_cache={};families=Counter();sizes=Counter();deficits=Counter()
    rows=data['certificates_by_triple'];require(len(rows)==368,'wrong positive-witness count')
    for key,row in rows.items():
        triple=tuple(map(int,key.split(',')))
        require(len(triple)==3 and all(0<=i<len(sides) for i in triple),'invalid triple side IDs')
        i=triple[0]
        if i not in angle_cache:
            source=center_link(sides[i]);found=[]
            for family,(target,(a,b)) in enumerate(zip(targets,ROOTS)):
                if rooted_isomorphic(source,target,a,b) or rooted_isomorphic(source,target,b,a):found.append(family)
            require(len(found)==1,'center-zero side is not in exactly one chosen angle orbit')
            angle_cache[i]=found[0]
        family=angle_cache[i];require(family==row['angle_family'],'wrong recorded angle family')
        ee,adj=assemble(sides,triple);deficit=check_witness(ee,adj,row['packing'],row['cover'])
        families[family]+=1;sizes[len(row['packing']),len(row['cover'])]+=1;deficits[deficit]+=1
    report={'date':'2026-12-02','status':'all positive witnesses passed read-only replay',
            'canonical_side_graphs':len(sides),'checked_model_representatives':len(rows),
            'angle_family_counts':dict(sorted(families.items())),
            'packing_cover_histogram':{f'{p},{c}':n for (p,c),n in sorted(sizes.items())},
            'deficit_histogram':dict(sorted(deficits.items())),
            'fully_marked_center_edges_per_model':30,'hidden_edges_added_per_model':54,
            'chosen_angle_orbits_checked_by_rooted_isomorphism':True,
            'coverage_scope':'This checker validates all bundled positive witnesses. A separate producer proves coverage of all fixed-angle compatible model orbits.',
            'formal_verification':'None: no Lean or Rocq proof checked',
            'sha256':{name:sha256((HERE/name).read_bytes()).hexdigest() for name in ('check.py','model-sides.json','positive-witnesses.json')},
            'elapsed_seconds':round(time.monotonic()-start,3)}
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
