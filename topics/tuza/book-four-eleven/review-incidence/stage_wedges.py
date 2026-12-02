#!/usr/bin/env python3
"""Independent conservative 93-type directed-wedge consistency review."""
from collections import Counter
from hashlib import sha256
from itertools import combinations,permutations
import json
from pathlib import Path
import subprocess
import time

from stage_incidence import HERE,CODE,CXX,decode,roots,run_json,read_profiles,failures

def empty_profiles(path):
    result=[]
    for line in path.read_text().splitlines():
        s,r,*values=line.split();v=list(map(int,values));count=v[64]
        assert len(v)==65+2*count
        result.append(((s,int(r)),(tuple(v[:64]),frozenset(zip(v[65::2],v[66::2])))))
    return result

def core_order(s,r):
    adj=decode(s);cc=sorted(adj[r]);rim=[(a,b) for a,b in combinations(cc,2) if b in adj[a]]
    if not rim:return cc
    assert len(rim)==1
    return list(rim[0])+sorted(set(cc)-set(rim[0]))

def normalize(a,b,p):
    if a>b:
        inverse=[0]*len(p)
        for i,v in enumerate(p):inverse[v]=i
        return b,a,tuple(inverse)
    return a,b,tuple(p)

def encoded(a,b,p,nr):return ((a*nr+b)<<8)|sum(v<<(2*i) for i,v in enumerate(p))



def main():
    start=time.monotonic();live=HERE.joinpath('final93-links.g6').read_text().splitlines();assert len(live)==93
    for name in ('empty_profiles','empty_supports','wedge_closure'):
        subprocess.run([CXX,'-std=c++17','-O3',str(CODE/(name+'.cpp')),'-o',str(HERE/name)],check=True)
    empty=roots(live,0);assert len(empty)==553
    rootfile=HERE/'empty-roots.txt';rootfile.write_text(''.join(f'{s} {r} 0\n' for s,r in empty))
    profile_stats=run_json([HERE/'empty_profiles',rootfile,HERE/'empty-profiles.txt'])
    observed=empty_profiles(HERE/'empty-profiles.txt')
    pair_stats=run_json([HERE/'empty_supports',HERE/'empty-profiles.txt',HERE/'empty-failures.txt'])
    observed_rows=[(key,[]) for key,value in observed]
    bad0=failures(HERE/'empty-failures.txt',observed_rows)
    one_rows=read_profiles(HERE/'one-edge-profiles.txt');bad1=failures(HERE/'one-edge-failures.txt',one_rows)
    graphs={s:decode(s) for s in live};allroots=[(s,r) for s in live for r in range(len(graphs[s]))];nr=len(allroots)
    ids={key:i for i,key in enumerate(allroots)};wedges={}
    for s,r in allroots:
        for c in sorted(graphs[s][r]):wedges[s,r,c]=len(wedges)
    reverse=[wedges[s,c,r] for s,r,c in wedges];maps=set();hist=Counter()
    def add(a,b,p):
        a,b,p=normalize(a,b,p);maps.add(encoded(a,b,p,nr))
    for left,right,p in bad0:
        assert left in ids and right in ids;add(ids[left],ids[right],p)
    for left,right,p in bad1:
        if left not in ids or right not in ids:continue
        old_left,old_right=core_order(*left),core_order(*right);asc_left=sorted(graphs[left[0]][left[1]]);asc_right=sorted(graphs[right[0]][right[1]])
        image=tuple(asc_right.index(old_right[p[old_left.index(v)]]) for v in asc_left)
        add(ids[left],ids[right],image)
    for i,(s,r) in enumerate(allroots):
        aa=sorted(graphs[s][r]);d=len(aa)
        if d==4:continue
        assert d in (2,3)
        for j in range(i,nr):
            t,q=allroots[j];bb=sorted(graphs[t][q])
            if len(bb)!=d:continue
            for p in permutations(range(d)):
                if all((aa[b] in graphs[s][aa[a]])==(bb[p[b]] in graphs[t][bb[p[a]]]) for a,b in combinations(range(d),2)):add(i,j,p)
    state_path=HERE/'wedge-states.txt'
    with state_path.open('w') as out:
        out.write(f'{len(live)} {nr} {len(wedges)}\n'+'\n'.join(live)+'\n')
        types={s:i for i,s in enumerate(live)}
        for s,r in allroots:
            cc=sorted(graphs[s][r]);out.write(' '.join(map(str,[types[s],len(cc),*(wedges[s,r,c] for c in cc)]))+'\n')
        out.write('\n'.join(map(str,reverse))+'\n')
        for key in sorted(maps):
            pair,mask=key>>8,key&255;i,j=divmod(pair,nr);d=len(graphs[allroots[i][0]][allroots[i][1]])
            p=[mask>>(2*k)&3 for k in range(d)];out.write(' '.join(map(str,[i,j,*p]))+'\n');hist[d]+=1
    assert nr==1008 and len(wedges)==3560 and len(maps)==550848
    closure_stats=run_json([HERE/'wedge_closure',state_path,HERE/'wedge-final-types.g6',HERE/'wedge-final-glues.txt'])
    final=set(HERE.joinpath('wedge-final-types.g6').read_text().splitlines());source_final=set((CODE/'final77-links.g6').read_text().splitlines())
    assert final==source_final and len(final)==77
    independent_keys=set()
    for line in HERE.joinpath('wedge-final-glues.txt').read_text().splitlines():
        a,b,*p=map(int,line.split());independent_keys.add(encoded(a,b,p,nr))
    assert len(independent_keys)==348021
    triangle_types={s for s in final if any(all(b in graphs[s][a] for a,b in combinations(t,2)) for t in combinations(range(len(graphs[s])),3))}
    positive={s for s in final if any(len(nn)==4 and any(b in graphs[s][a] for a,b in combinations(nn,2)) for nn in graphs[s])}
    assert positive=={'HCrfbo{','J?BF@w{u@s?','J?Bcv@[MVC?'} and triangle_types==positive
    assert all(not any(len(nn)==4 and sum(b in graphs[s][a] for a,b in combinations(nn,2))==2 for nn in graphs[s]) for s in final)
    # Structural bridge used by the four-center step: every vertex of a link
    # triangle is a degree-four root with exactly one induced neighbor edge.
    checked_triangles=0
    for s in positive:
        adj=graphs[s]
        for triangle in combinations(range(len(adj)),3):
            if not all(b in adj[a] for a,b in combinations(triangle,2)):continue
            checked_triangles+=1
            for v in triangle:assert len(adj[v])==4 and sum(b in adj[a] for a,b in combinations(adj[v],2))==1
    report={'date':'2026-12-02','independent_empty_profiles':profile_stats,'empty_pair_supports':pair_stats,
            'initial_types':len(live),'roots':nr,'ordered_wedges':len(wedges),'initial_glues':len(maps),
            'initial_glues_by_codegree':dict(sorted(hist.items())),'wedge_closure':closure_stats,
            'final_glues':len(independent_keys),'final_types':len(final),'final_positive_types':sorted(positive),
            'final_two_edge_matching_types':0,'final_triangle_free_types':len(final-triangle_types),'positive_link_triangles_checked':checked_triangles,
            'every_positive_triangle_vertex_is_degree4_one_edge_root':True,
            'low_codegree_scope':'All degree-two/three common-graph isomorphisms retained; no low-codegree reducer assumed.',
            'formal_verification':'None: no Lean or Rocq proof checked','elapsed_seconds':round(time.monotonic()-start,3),
            'sha256':{name:sha256((CODE/name).read_bytes()).hexdigest() for name in ('empty_profiles.cpp','empty_supports.cpp','wedge_closure.cpp','stage_wedges.py')}}
    HERE.joinpath('wedge-results.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))

if __name__=='__main__':main()
