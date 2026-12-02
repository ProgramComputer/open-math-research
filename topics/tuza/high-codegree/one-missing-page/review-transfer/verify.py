#!/usr/bin/env python3
"""Independent side optimization and six-center positive transfer replay."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations,permutations
import json
from pathlib import Path
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent
CENTERS=tuple(range(6));EDGES=tuple(combinations(CENTERS,2));INDEX={e:i for i,e in enumerate(EDGES)}
ENDPOINTS=[(1<<a)|(1<<b) for a,b in EDGES]
TRIS=[(t,sum(1<<INDEX[e] for e in combinations(t,2))) for t in combinations(CENTERS,3)]
PRESENT=set(EDGES)-{(0,1)}
NEIGHBORS={i:tuple(j for j in CENTERS if j!=i and (min(i,j),max(i,j))!=(0,1)) for i in CENTERS}

def edge(a,b):return tuple(sorted((a,b)))
def image(mask,p):return sum(1<<INDEX[edge(p[a],p[b])] for i,(a,b) in enumerate(EDGES) if mask>>i&1)
def remap(mask,p):return sum(1<<p[i] for i in range(len(p)) if mask>>i&1)
def key(f,q):return f.bit_count(),q.bit_count(),(f&q).bit_count()

def decode(s):
    n=ord(s[0])-63;out=set();j=0
    for b in range(n):
        for a in range(b):
            if (ord(s[1+j//6])-63)>>(5-j%6)&1:out.add((a,b))
            j+=1
    return n,out

def domain():
    group=[a+b for a in permutations(range(4)) for b in permutations((4,5))]
    seen=set();affected=[];all_classes=0;admissible_labels=0
    for mask in range(32768):
        if mask in seen:continue
        orbit={image(mask,p) for p in group};assert not seen&orbit;seen|=orbit;all_classes+=1
        degrees=[sum(mask>>i&1 for i,e in enumerate(EDGES) if v in e) for v in range(6)]
        if max(degrees[:4])<=4:affected.append(mask);admissible_labels+=len(orbit)
    assert len(seen)==32768 and all_classes==1144 and len(affected)==996
    ordinary=json.loads((HERE/'ordinary-sites.json').read_text());assert len(ordinary)==122
    assert len({r['site'] for r in ordinary})==122
    for row in ordinary:
        n,es=decode(row['graph']);assert n==row['order'] and n in (10,11)
        mask=row['site'];expected=set(combinations(range(5),2))|{(i,5+i) for i in range(5)}
        expected|={(a+5,b+5) for i,(a,b) in enumerate(EDGES) if mask>>i&1}
        assert expected==es and all(max(e)<n for e in expected)
        assert all(sum(mask>>j&1 for j,e in enumerate(EDGES) if i in e)<=4 for i in range(5))
    return [(m,4) for m in affected]+[(r['site'],5) for r in ordinary],ordinary,admissible_labels

@lru_cache(None)
def decompose(mask):
    if not mask:return ()
    for t,bits in TRIS:
        if mask&bits==bits:
            rest=decompose(mask^bits)
            if rest is not None:return (t,)+rest
    return None

def side_witness(graph,k,free,req,w):
    value,a,m,q=w;assert not a&m and (a|m)&graph==a|m
    assert decompose(a) is not None;occupied=0
    for i in range(15):
        if m>>i&1:
            assert not occupied&ENDPOINTS[i];occupied|=ENDPOINTS[i]
    assert occupied&((1<<k)-1)&~free==0 and req&q==req
    for v in range(k,6):
        if not any(graph>>j&1 and v in e for j,e in enumerate(EDGES)):assert not q>>v&1
    assert all(q&ENDPOINTS[i] for i in range(15) if graph>>i&1 and not (a|m)>>i&1)
    assert value==a.bit_count()//3-m.bit_count()+q.bit_count()

def profiles(work,rows,cxx):
    binary=work/'profiles'
    subprocess.run([cxx,'-std=c++17','-O3',str(HERE/'profiles.cpp'),'-o',str(binary)],check=True)
    output=work/'profile-witnesses.txt'
    with output.open('w') as out:
        subprocess.run([str(binary)],input=''.join(f'{m} {k}\n' for m,k in rows),text=True,stdout=out,check=True)
    tables={};checked=0
    with output.open() as source,(work/'profile-values.txt').open('w') as dest:
        for line in source:
            v=list(map(int,line.split()));graph,k=v[:2];size=1<<k;values=v[2:];assert len(values)==4*size*size
            table=[]
            for i in range(size*size):
                w=tuple(values[4*i:4*i+4]);free,req=divmod(i,size)
                side_witness(graph,k,free,req,w);table.append(w);checked+=1
            tables[graph,k]=table
            dest.write(f'{graph} {k} '+' '.join(str(w[0]) for w in table)+'\n')
    return tables,checked

def envelope(ordinary,tables):
    worst={}
    for row in ordinary:
        m=row['site'];table=tables[m,5]
        for f in range(32):
            for q in range(32):
                state=key(f,q);value=table[32*f+q][0]
                if state not in worst or value>worst[state][0]:worst[state]=(value,m,f,q)
    assert len(worst)==56
    return worst

def normalized(t):
    kept={tuple(e) for e in t['kept_pages']};packed=[tuple(sorted(v)) for v in t['packed_clique_triangles']]
    part=set(t['first_triple']);req=[set(v) for v in t['required_page_spokes']]
    assert len(part)==3 and part<=set(CENTERS) and kept<=PRESENT and len(req)==6
    used=set()
    for tri in packed:
        assert set(tri)<=set(CENTERS)
        ee=set(combinations(tri,2));assert len(ee)==3 and not used&ee and not kept&ee;used|=ee
    cover={e for e in EDGES if (e[0] in part)==(e[1] in part)};assert len(cover)==6
    assert all(set(combinations(tri,2))&cover for tri,_ in TRIS)
    for i in CENTERS:assert req[i]<=set(NEIGHBORS[i])
    assert all(e in cover or e[1] in req[e[0]] or e[0] in req[e[1]] for e in PRESENT)
    return {'kept':kept,'packed':packed,'part':part,'required':req}

def states(t):
    f=[];q=[]
    for i in CENTERS:
        f.append(sum(1<<j for j,v in enumerate(NEIGHBORS[i]) if edge(i,v) not in t['kept']))
        q.append(sum(1<<j for j,v in enumerate(NEIGHBORS[i]) if v in t['required'][i]))
    return f,q

def bank(worst,work):
    supplied=json.loads((HERE/'templates.json').read_text());assert len(supplied)==6;plans={};images=0
    for original in supplied:
        base=normalized(original);f,q=states(base)
        cost=6-2*(len(base['kept'])+len(base['packed']))+sum(worst[key(f[i],q[i])][0] for i in range(2,6))
        assert original['endpoint_states']==[16*f[0]+q[0],16*f[1]+q[1]] and original['upper_constant']==cost
        for common in permutations(range(2,6)):
            for swapped in (False,True):
                p=(1,0,*common) if swapped else (0,1,*common)
                req=[set() for _ in CENTERS]
                for i in CENTERS:req[p[i]]={p[j] for j in base['required'][i]}
                raw={'kept_pages':[edge(p[a],p[b]) for a,b in base['kept']],
                     'packed_clique_triangles':[tuple(p[v] for v in tri) for tri in base['packed']],
                     'first_triple':[p[i] for i in base['part']],'required_page_spokes':[list(v) for v in req]}
                t=normalized(raw);f,q=states(t)
                c=6-2*(len(t['kept'])+len(t['packed']))+sum(worst[key(f[i],q[i])][0] for i in range(2,6))
                assert c==cost
                state=256*(16*f[0]+q[0])+16*f[1]+q[1];images+=1
                if state not in plans or c<plans[state]['cost']:plans[state]={'template':t,'cost':c}
    assert images==288 and len(plans)==71
    with (work/'templates.txt').open('w') as dest:
        for state in range(65536):dest.write(f'{plans[state]["cost"] if state in plans else 150} 0 0\n')
    return plans

def instantiate(endpoint_a,endpoint_b,p,state,plans,tables,worst):
    t=plans[state]['template'];f,q=states(t);left,right=divmod(state,256)
    page={e:6+INDEX[e] for e in PRESENT}
    es=set(EDGES);packing=[(i,j,page[i,j]) for i,j in t['kept']]+list(t['packed'])
    selected={e for e in EDGES if (e[0] in t['part'])==(e[1] in t['part'])}
    for i in CENTERS:
        if i==0:graph=endpoint_a;local=list(page[edge(i,j)] for j in NEIGHBORS[i])+[21,22];w=tables[endpoint_a,4][left]
        elif i==1:
            graph=endpoint_b;inv=[p.index(j) for j in range(4)]
            local=[page[edge(i,2+inv[j])] for j in range(4)]+[23,24]
            mapped=16*remap(right//16,p)+remap(right%16,p);w=tables[endpoint_b,4][mapped]
        else:
            _,graph,ff,qq=worst[key(f[i],q[i])]
            perm=next(p for p in permutations(range(5)) if remap(f[i],p)==ff and remap(q[i],p)==qq)
            inv=[perm.index(j) for j in range(5)]
            local=[page[edge(i,NEIGHBORS[i][inv[j]])] for j in range(5)]+[21+2*i]
            w=tables[graph,5][32*ff+qq]
        es|={edge(i,v) for v in local}
        es|={edge(local[a],local[b]) for j,(a,b) in enumerate(EDGES) if graph>>j&1}
        _,outer,matching,cover=w
        packing += [tuple(local[v] for v in tri) for tri in decompose(outer)]
        for j,(a,b) in enumerate(EDGES):
            if matching>>j&1:packing.append((i,local[a],local[b]))
            if (outer|matching)>>j&1:selected.add(edge(local[a],local[b]))
        selected|={edge(i,local[j]) for j in range(6) if cover>>j&1}
    used=set();marked={e for e in es if e[0]<6}
    for tri in packing:
        ee=set(combinations(sorted(tri),2));assert len(ee)==3 and ee<=es and not used&ee;used|=ee
    assert selected<=es and used-marked<=selected and len(selected)<=2*len(packing)
    vv={v for e in es for v in e};adj={v:{b if a==v else a for a,b in es if v in (a,b)} for v in vv}
    assert max(map(len,adj.values()))<=11 and max(len(adj[a]&adj[b]) for a,b in es)<=5
    def targets(edges):
        return {tuple(sorted((i,a,b))) for i in CENTERS for a,b in combinations(adj[i],2) if edge(a,b) in edges}
    target=targets(es);assert all(set(combinations(tri,2))&selected for tri in target)
    membership={v:{i for i in CENTERS if v in adj[i]} for v in vv-set(CENTERS)}
    invisible={edge(a,b) for a,b in combinations(sorted(membership),2) if not membership[a]&membership[b]}
    assert not es&invisible and targets(es|invisible)==target
    return {'endpoint_masks':[endpoint_a,endpoint_b],'second_endpoint_permutation':list(p),'boundary_state':state,
            'edges':[list(e) for e in sorted(es)],'packing':[list(tri) for tri in packing],
            'cover':[list(e) for e in sorted(selected)],'invisible_edges':len(invisible),
            'defect':len(selected)-2*len(packing)}

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--cxx',default='c++')
    ap.add_argument('--output',type=Path);ap.add_argument('--witnesses',type=Path);args=ap.parse_args();started=time.monotonic()
    rows,ordinary,labelled=domain()
    with tempfile.TemporaryDirectory(prefix='missing-page-review-') as directory:
        work=Path(directory);tables,checked=profiles(work,rows,args.cxx);worst=envelope(ordinary,tables)
        plans=bank(worst,work)
        binary=work/'check_pairs'
        subprocess.run([args.cxx,'-std=c++17','-O3',str(HERE/'check_pairs.cpp'),'-o',str(binary)],check=True)
        result=subprocess.run([str(binary)],cwd=work,capture_output=True,text=True,check=True)
        pairs=json.loads((work/'pair-check.json').read_text());assert pairs['failures']==0
        assert pairs['canonical_affected_classes']==996 and pairs['rooted_cases_tested']==11916144
        composed=[]
        for line in (work/'pair-plans.txt').read_text().splitlines():
            state,count,a,b,p,i,j=line.split();state,a,b,i,j=map(int,(state,a,b,i,j));assert state==256*i+j
            composed.append(instantiate(a,b,tuple(map(int,p)),state,plans,tables,worst))
    if args.witnesses:args.witnesses.write_text(json.dumps(composed,indent=2)+'\n')
    report={'status':'Independent six-center transfer accepted, conditional on the separate ordinary-site classification',
            'raw_affected_masks':32768,'page_bounded_labelled_masks':labelled,'canonical_affected_classes':996,
            'ordinary_types_supplied':122,'checked_side_profile_coordinates':checked,
            'ordinary_state_symmetry_classes':len(worst),'base_templates':6,'transported_templates':288,
            'boundary_state_pairs':len(plans),'canonical_pair_scan':pairs,
            'complete_graph_certificates_reconstructed':len(composed),
            'all_center_invisible_completions_checked':True,
            'ordinary_classification_scope':'The separate singleton review must establish that every ordinary center has one of these 122 complete link types, or already reduces.',
            'formal_verification':'None: exact finite check and paper composition, no Lean or Rocq theorem',
            'source_sha256':{name:sha256((HERE/name).read_bytes()).hexdigest() for name in ['verify.py','profiles.cpp','check_pairs.cpp','ordinary-sites.json','templates.json']},
            'elapsed_seconds':round(time.monotonic()-started,3)}
    if args.output:args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
