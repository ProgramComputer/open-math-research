#!/usr/bin/env python3
"""Construct and exactly check dense K12-F packings and whole-block budgets.

The proof covers every graph F with <=5 edges. geng supplies a small independent
instance replay, not the logical completeness of the case argument.
"""
import argparse
from itertools import combinations
from hashlib import sha256
import json
from pathlib import Path
import subprocess

HERE=Path(__file__).resolve().parent
V=tuple(range(12));COMPLETE=set(combinations(V,2))
def edge(a,b):return tuple(sorted((a,b)))

def base_design():
    blocks={tuple(sorted((x+t)%13 for x in block)) for block in ((0,1,4),(0,2,7)) for t in range(13)}
    all_pairs=[e for t in blocks for e in combinations(t,2)]
    assert len(blocks)==26 and len(all_pairs)==len(set(all_pairs))==78
    packing=sorted(t for t in blocks if 12 not in t)
    used={e for t in packing for e in combinations(t,2)};leave=COMPLETE-used
    assert len(packing)==20 and len(used)==60 and len(leave)==6
    assert all(sum(v in e for e in leave)==1 for v in V)
    return packing,leave

BASE,LEAVE=base_design()
def all_matchings(ee,vertices=frozenset(V)):
    if not vertices:yield ();return
    a=min(vertices);other=vertices-{a}
    for b in sorted(other):
        if edge(a,b) in ee:
            for rest in all_matchings(ee,other-{b}):yield (edge(a,b),)+rest
    yield from all_matchings(ee,other)

def complete_matching(partial,triangle=None):
    occupied={v for e in partial for v in e};forbidden=set(combinations(sorted(triangle),2)) if triangle else set()
    assert not set(partial)&forbidden
    def find(available):
        if not available:return ()
        a=min(available)
        for b in sorted(available-{a}):
            if edge(a,b) in forbidden:continue
            rest=find(available-{a,b})
            if rest is not None:return (edge(a,b),)+rest
        return None
    rest=find(set(V)-occupied);assert rest is not None
    return set(partial)|set(rest)

def design_with(matching,triangle=None):
    # The group preserving a perfect matching is transitive on triples meeting
    # three different pairs, so a prescribed allowed triangle can be retained.
    source_mate={a:b for e in LEAVE for a,b in (e,e[::-1])}
    target_mate={a:b for e in matching for a,b in (e,e[::-1])}
    mapping={}
    if triangle:
        assert not set(combinations(sorted(triangle),2))&matching
        for a,b in zip(BASE[0],sorted(triangle)):
            mapping[a]=b;mapping[source_mate[a]]=target_mate[b]
    source_pairs=[e for e in sorted(LEAVE) if e[0] not in mapping]
    target_pairs=[e for e in sorted(matching) if e[0] not in mapping.values()]
    for (a,b),(c,d) in zip(source_pairs,target_pairs):mapping[a]=c;mapping[b]=d
    assert set(mapping)==set(V) and set(mapping.values())==set(V)
    pp=[tuple(sorted(mapping[v] for v in t)) for t in BASE]
    assert {edge(mapping[a],mapping[b]) for a,b in LEAVE}==matching
    if triangle:assert tuple(sorted(triangle)) in pp
    return pp

def dense_packing(five):
    assert len(five)==5;triangle=next((t for t in combinations(V,3) if set(combinations(t,2))<=five),None)
    matching=max(all_matchings(five),key=len)
    if triangle:
        outside=next(e for e in sorted(five) if e not in set(combinations(triangle,2)))
        packing=design_with(complete_matching((outside,),triangle),triangle);case='triangle'
    elif len(matching)>=3:
        packing=design_with(complete_matching(matching[:3]));case='three_missing_matching_edges'
    elif len(matching)==2:
        remaining=five-set(matching)
        a,b=next((a,b) for a,b in combinations(sorted(remaining),2) if set(a)&set(b))
        triangle=tuple(sorted(set(a)|set(b)));assert len(triangle)==3
        packing=design_with(complete_matching(matching,triangle),triangle);case='triangle_free_matching_two'
    else:
        center=next(v for v in V if all(v in e for e in five));leaves=sorted({v for e in five for v in e}-{center})
        first,second=[t for t in BASE if 0 in t][:2];four=[v for t in (first,second) for v in t if v!=0]
        partner=next(v for e in LEAVE if 0 in e for v in e if v!=0)
        mapping={0:center,partner:leaves[4],**dict(zip(four,leaves[:4]))}
        mapping.update(zip(sorted(set(V)-set(mapping)),sorted(set(V)-set(mapping.values()))))
        packing=[tuple(sorted(mapping[v] for v in t)) for t in BASE];case='five_edge_star'
    removed=[t for t in packing if set(combinations(t,2))&five]
    assert len(removed)<=2
    return [t for t in packing if t not in removed],case,removed

def partition_without_cut(f):
    for left in combinations(V,6):
        left=set(left)
        if all((a in left)==(b in left) for a,b in f):return sorted(left),sorted(set(V)-left)
    raise AssertionError('no whole-component balanced partition')

def decode(record):
    assert ord(record[0])-63==10;f=set();k=0
    for b in range(10):
        for a in range(b):
            if (ord(record[1+k//6])-63)>>(5-k%6)&1:f.add((a+2,b+2))
            k+=1
    return f

def check_instance(f):
    five=set(f)
    for e in combinations(range(2,12),2):
        if len(five)==5:break
        five.add(e)
    packing,case,discarded=dense_packing(five);used=set()
    for t in packing:
        te=set(combinations(t,2));assert te<=COMPLETE-f and not te&used;used|=te
    assert len(packing)>=18
    left,right=partition_without_cut(f)
    cover=[e for e in sorted(COMPLETE-f) if (e[0] in left)==(e[1] in left)]
    assert len(cover)==30-len(f)
    assert all(set(combinations(t,2))&set(cover) for t in combinations(V,3) if set(combinations(t,2))<=COMPLETE-f)
    outside_budget=2*len(f);assert len(cover)+outside_budget<=2*len(packing)
    return {'missing_edges':sorted(f),'extension_to_five':sorted(five),'construction_case':case,
            'discarded_base_triangles':discarded,'packing':packing,'partition':[left,right],
            'internal_cover':cover,'maximum_external_incident_edges':outside_budget,
            'budget_slack':2*len(packing)-len(cover)-outside_budget}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--geng',type=Path,required=True)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--write-certificates',type=Path)
    args=ap.parse_args()
    args.geng=args.geng.resolve()
    records=subprocess.check_output([str(args.geng),'-q','10','0:5'],text=True).splitlines()
    checked=[dict(graph6=s,**check_instance(decode(s))) for s in records]
    by_edges={r:sum(len(c['missing_edges'])==r for c in checked) for r in range(6)}
    assert by_edges=={0:1,1:1,2:2,3:5,4:11,5:26} and len(checked)==46
    # Parity/cut barrier for the next missing graph, a seven-vertex path.
    path={edge(v,v+1) for v in range(2,8)};j=COMPLETE-path
    odd=[v for v in V if sum(v in e for e in j)%2];assert len(odd)==10
    cut_cover=min(sum((a in set(left))==(b in set(left)) for a,b in j)
                  for size in range(13) for left in combinations(V,size))
    assert cut_cover==25 and len(j)==60 and (len(j)-(len(odd)+1)//2)//3==18
    result={'base_packing':BASE,'base_leave_perfect_matching':sorted(LEAVE),
            'checked_missing_graph_classes':len(checked),'counts_by_missing_edges':by_edges,
            'least_checked_packing_size':min(len(c['packing']) for c in checked),
            'least_whole_block_budget_slack':min(c['budget_slack'] for c in checked),
            'six_edge_path_barrier':{'missing_edges':sorted(path),'block_edges':60,'odd_degree_vertices':odd,
                                     'triangle_packing_upper_bound':18,'least_cut_cover':cut_cover,
                                     'all_boundary_edges_charge':12,'charged_cover_total':37},
            'claim_status':'reviewed local reduction and method obstruction; no Lean/Rocq proof or priority claim',
            'certificates':checked}
    if args.write_certificates:
        args.write_certificates.write_text(json.dumps(result,indent=2)+'\n')
    report={k:v for k,v in result.items() if k not in ('certificates','base_packing')}
    report['generator_command']='geng -q 10 0:5'
    report['generator_sha256']=sha256(args.geng.read_bytes()).hexdigest()
    report['generated_input_sha256']=sha256(('\n'.join(records)+'\n').encode()).hexdigest()
    report['source_sha256']={'verify.py':sha256(Path(__file__).read_bytes()).hexdigest()}
    report['saved_certificates_sha256']=sha256((HERE/'certificates.json').read_bytes()).hexdigest()
    if args.output:
        args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
