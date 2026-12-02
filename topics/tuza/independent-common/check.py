"""Exact obstruction to two-center certificates with marked edges only at the centers."""
from itertools import combinations
from pathlib import Path
import json
import argparse

EDGES=[(0,5),(0,8),(0,9),(1,5),(1,8),(1,9),(2,6),(2,7),(2,9),(2,10),
       (3,6),(3,7),(3,9),(3,10),(4,7),(4,8),(4,10),(5,7),(5,10),(6,8)]
ROOT=2

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    adj=[set() for _ in range(11)]
    for a,b in EDGES:adj[a].add(b);adj[b].add(a)
    if any(adj[a]&adj[b] for a,b in EDGES):raise ValueError('link is not triangle-free')
    common=sorted(adj[ROOT]);private=[v for v in range(11) if v!=ROOT and v not in common]
    if len(common)!=4:raise ValueError('wrong root degree')
    vertices=private+common;n=len(private);d=len(vertices)
    edges=[(a,b) for a,b in combinations(range(d),2) if vertices[b] in adj[vertices[a]]]
    matching=[(0,0,0)]
    for i,(a,b) in enumerate(edges):
        used=(1<<a)|(1<<b)
        matching += [(v|used,e|(1<<i),s+1) for v,e,s in matching[:] if not used&v]
    exposed=[]
    for q in range(1<<d):
        exposed.append(sum(1<<i for i,(a,b) in enumerate(edges) if not(q>>a&1 or q>>b&1)))
    none={};core=[{} for _ in common]
    for occupied,used,size in matching:
        relevant=sum(1<<i for i,(a,b) in enumerate(edges)
                     if not used>>i&1 and occupied&((1<<a)|(1<<b)))
        for q in range(1<<d):
            if not exposed[q]&relevant:
                active=bool(occupied&~q)
                state=((occupied&~q)>>n,q>>n,active)
                none[state]=min(none.get(state,99),q.bit_count()-size)
        for r in range(4):
            forced=1<<(n+r)
            if occupied&forced:continue
            needed=relevant|sum(1<<i for i,(a,b) in enumerate(edges) if (1<<a|1<<b)&forced)
            for q in range(1<<d):
                if exposed[q]&needed:continue
                state=q>>n
                core[r][state]=min(core[r].get(state,99),q.bit_count()-size)
    no_core_selected=1+2*min(none.values())
    no_core_unselected=min(x+y for (r,q,active),x in none.items() for (s,t,other),y in none.items()
                            if (active or other) and not r&~t and not s&~q)
    core_selected=min(-1+x+y for row in core for x in row.values() for y in row.values())
    core_unselected=min(-2+x+y for row in core for q,x in row.items() for t,y in row.items() if q|t==15)
    values=dict(no_core_triangle_uv_selected=no_core_selected,
                no_core_triangle_uv_unselected=no_core_unselected,
                core_triangle_uv_selected=core_selected,
                core_triangle_uv_unselected=core_unselected)
    if min(values.values())<1:raise ValueError(('certificate exists',values))
    zeros=sorted((r,q) for (r,q,active),value in none.items() if value==0 and active)
    local={(0,1)}|{(v,2+c) for v in (0,1) for c in range(4)}
    for side in (0,1):
        mapping={ROOT:1-side,**{v:2+i for i,v in enumerate(common)},
                 **{v:6+6*side+i for i,v in enumerate(private)}}
        local|={tuple(sorted((mapping[a],mapping[b]))) for a,b in EDGES}
        local|={(side,mapping[a]) for a in private}
    degree=[sum(v in e for e in local) for v in range(18)]
    local_adj=[set() for _ in range(18)]
    for a,b in local:local_adj[a].add(b);local_adj[b].add(a)
    codegrees=[len(local_adj[a]&local_adj[b]) for a,b in local]
    if max(codegrees)!=4:raise ValueError('wrong local triangle multiplicity')
    for a,b in local:
        c=local_adj[a]&local_adj[b]
        if len(c)==4 and any(x in c and y in c for x,y in local):raise ValueError('dense maximum-codegree edge')
    triangles=[t for t in combinations(range(18),3) if set(combinations(t,2))<=local]
    if len(triangles)!=36 or len(local)!=53 or max(degree)!=11:raise ValueError('bad glued graph')
    report=dict(link_graph6='J?B@`zI{@w?',root=ROOT,common_vertices=common,private_vertices=private,
                link_edges=EDGES,side_matchings=len(matching),zero_states=zeros,
                minimum_deficits=values,local_vertices=18,local_edges=len(local),
                local_triangles=len(triangles),local_maximum_degree=max(degree),local_degrees=degree,
                local_maximum_codegree=max(codegrees),
                local_edge_list=sorted(local))
    if args.output:args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ['side_matchings','zero_states','minimum_deficits',
                                          'local_vertices','local_edges','local_triangles']},indent=2))

if __name__=='__main__':main()
