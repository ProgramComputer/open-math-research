#!/usr/bin/env python3
"""Independent P3 rooted-component pruning audit; no producer imports."""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import platform
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent
WORK=HERE.parents[4]
SCRATCH=WORK/'p3-pruning-review'
PRODUCER=WORK/'p3-compatible'

def decode(record):
    n=ord(record[0])-63;assert 0<=n<=62
    assert len(record)==1+(n*(n-1)//2+5)//6
    adj=[0]*n;k=0
    for b in range(n):
        for a in range(b):
            if (ord(record[1+k//6])-63)>>(5-k%6)&1:adj[a]|=1<<b;adj[b]|=1<<a
            k+=1
    return adj

def edges(adj):return [(a,b) for a,b in combinations(range(len(adj)),2) if adj[a]>>b&1]
def count(adj,mask):return sum((adj[v]&mask).bit_count() for v in range(len(adj)) if mask>>v&1)//2

def roots(adj):
    result={}
    for r,common in enumerate(adj):
        if common.bit_count()!=4 or count(adj,common)!=2:continue
        degree={v:(adj[v]&common).bit_count() for v in range(len(adj)) if common>>v&1}
        if sorted(degree.values())==[0,1,1,2]:
            result[r]=next(v for v,d in degree.items() if d==2)
    return result

def necessary(adj):
    if any(a.bit_count()==4 and count(adj,a)>2 for a in adj):return False
    if any((adj[a]&adj[b]).bit_count()>2 for a,b in edges(adj)):return False
    return bool(roots(adj))

def verify_singleton(adj,tmask,mmask,q):
    n=len(adj);ee=edges(adj)
    triangles=[t for t in combinations(range(n),3) if all(adj[a]>>b&1 for a,b in combinations(t,2))]
    assert tmask>>len(triangles)==0 and mmask>>len(ee)==0 and q>>n==0
    used=set();packed=0
    for i,t in enumerate(triangles):
        if tmask>>i&1:
            te=set(combinations(t,2));assert not used&te;used|=te;packed+=1
    matching=[e for i,e in enumerate(ee) if mmask>>i&1]
    occupied=[v for e in matching for v in e]
    assert matching and len(set(occupied))==len(occupied) and not set(matching)&used
    assert packed+q.bit_count()<=len(matching)
    selected_link=used|set(matching)
    assert all(not set(e)&set(occupied) or e in selected_link or any(q>>v&1 for v in e) for e in ee)

def catalog(geng,cxx):
    selected={};coverage=[]
    for n in range(5,12):
        records=subprocess.check_output([str(geng),'-cq','-d2','-D4',str(n)],text=True).splitlines()
        kept=0
        for record in records:
            adj=decode(record);assert len(adj)==n and all(2<=a.bit_count()<=4 for a in adj)
            if necessary(adj):selected[record]=adj;kept+=1
        coverage.append({'order':n,'generated_connected_min2_max4':len(records),'structurally_selected_P3_types':kept})
    with tempfile.TemporaryDirectory(prefix='p3-pruning-singletons-') as tmp:
        binary=Path(tmp)/'singletons'
        subprocess.run([cxx,'-std=c++17','-O3',str(HERE/'singleton.cpp'),'-o',str(binary)],
                       check=True,capture_output=True,text=True)
        text=''.join(f'{len(adj)} {s}\n' for s,adj in selected.items())
        run=subprocess.run([str(binary)],input=text,text=True,capture_output=True,check=True)
    retained={};seen=set();removed=0
    for line in run.stdout.splitlines():
        fields=line.split();kind,n,s=fields[:3];assert s in selected and s not in seen
        seen.add(s);adj=selected[s];assert int(n)==len(adj)
        if kind=='P':verify_singleton(adj,*map(int,fields[3:]));removed+=1
        else:assert kind=='R' and len(fields)==3;retained[s]=adj
    assert seen==set(selected)
    sides=defaultdict(list)
    for s,adj in retained.items():
        for root,middle in roots(adj).items():
            common=[v for v in range(len(adj)) if adj[root]>>v&1]
            tips=sorted(v for v in common if (adj[v]&adj[root]).bit_count()==1)
            isolated=next(v for v in common if not adj[v]&adj[root])
            private=[v for v in range(len(adj)) if v!=root and v not in common]
            internal=[sum(1<<j for j,b in enumerate(private) if adj[a]>>b&1) for a in private]
            for end0,end1 in (tips,tips[::-1]):
                order=(end0,middle,end1,isolated)
                ct=[sum(1<<j for j,b in enumerate(private) if adj[a]>>b&1) for a in order]
                key=(len(private),*internal,*ct);sides[key].append((s,root,order))
    compared=False
    if (PRODUCER/'root-data.json').exists():
        old=json.loads((PRODUCER/'root-data.json').read_text());old_side={};old_types=defaultdict(set)
        for row in old:
            keys=set()
            for s,r,order in row:
                adj=decode(s);private=[v for v in range(len(adj)) if v!=r and not adj[r]>>v&1]
                internal=[sum(1<<j for j,b in enumerate(private) if adj[a]>>b&1) for a in private]
                ct=[sum(1<<j for j,b in enumerate(private) if adj[a]>>b&1) for a in order]
                keys.add((len(private),*internal,*ct));old_types[s].add(r)
            assert len(keys)==1;key=keys.pop();assert key not in old_side;old_side[key]=row
        assert set(retained)==set(old_types) and set(sides)==set(old_side)
        for s,adj in retained.items():assert set(roots(adj))==old_types[s]
        for key,row in sides.items():assert set((s,r,tuple(o)) for s,r,o in old_side[key])==set(row)
        compared=True
    result={'coverage':coverage,'selected_types':len(selected),'singleton_certificates_checked':removed,
            'retained_types':len(retained),'retained_orders':dict(Counter(len(a) for a in retained.values())),
            'P3_root_occurrences':sum(len(roots(a)) for a in retained.values()),
            'side_keys':len(sides),'common_labelings':sum(map(len,sides.values())),
            'producer_catalog_exactly_matches':compared,
            'singleton_certificate_output_sha256':sha256(run.stdout.encode()).hexdigest()}
    SCRATCH.mkdir(exist_ok=True)
    (SCRATCH/'singleton-certificates.txt').write_text(run.stdout)
    (SCRATCH/'catalog.json').write_text(json.dumps({'summary':result,'retained':list(retained),
        'sides':[{'key':key,'origins':row} for key,row in sorted(sides.items())]},separators=(',',':'))+'\n')
    return result,retained,sides

def core_table():
    core={(0,1),(2,3),(3,4)}|{(z,c) for z in (0,1) for c in range(2,6)}
    ee=sorted(core);triangles=[t for t in combinations(range(6),3) if set(combinations(t,2))<=core]
    packings={}
    for mask in range(1<<len(triangles)):
        packing=[t for i,t in enumerate(triangles) if mask>>i&1]
        used=[e for t in packing for e in combinations(t,2)]
        if len(set(used))==len(used):packings[frozenset(used)]=len(packing)
    best={}
    for mask in range(1<<len(ee)):
        cover={e for i,e in enumerate(ee) if mask>>i&1}
        if any(not set(combinations(t,2))&cover for t in triangles):continue
        for used,size in packings.items():
            if any(min(e)>=2 and e not in cover for e in used):continue
            coord=[]
            for z in (0,1):
                spent=sum(1<<(c-2) for c in range(2,6) if (z,c) in used)
                covered=sum(1<<(c-2) for c in range(2,6) if (z,c) in cover)
                coord.append(16*spent+covered)
            key=tuple(coord);best[key]=min(best.get(key,99),len(cover)-2*size)
    assert len(packings)==21 and len(best)==5376
    assert all(best.get((b,a))==cost for (a,b),cost in best.items())
    return best

def pair_layer(sides,cxx):
    keys=sorted(sides);core=core_table()
    lines=[f'{len(keys)} {len(core)}']
    lines += [f'{a} {b} {cost}' for (a,b),cost in sorted(core.items())]
    lines += [' '.join(map(str,key)) for key in keys]
    with tempfile.TemporaryDirectory(prefix='p3-pruning-pairs-') as tmp:
        binary=Path(tmp)/'pairs'
        subprocess.run([cxx,'-std=c++17','-O3',str(HERE/'pairs.cpp'),'-o',str(binary)],
                       check=True,capture_output=True,text=True)
        run=subprocess.run([str(binary)],input='\n'.join(lines)+'\n',text=True,
                           capture_output=True,check=True)
    profiles={};failed=set();summary=None
    for line in run.stdout.splitlines():
        tokens=line.split();tag=tokens.pop(0);values=list(map(int,tokens))
        if tag=='V':
            i,*p=values;assert len(p)==256 and i not in profiles;profiles[i]=p
        elif tag=='F':
            i,j=values;assert 0<=i<=j<len(keys) and (i,j) not in failed;failed.add((i,j))
        else:assert tag=='S' and summary is None;summary=values
    assert set(profiles)==set(range(len(keys))) and summary[0]==len(keys) and summary[2]==len(failed)
    compared=False
    if (PRODUCER/'root-data.json').exists() and (PRODUCER/'failures.txt').exists():
        old=json.loads((PRODUCER/'root-data.json').read_text());index={key:i for i,key in enumerate(keys)}
        old_indices=[]
        for row in old:
            s,r,order=row[0];adj=decode(s);private=[v for v in range(len(adj)) if v!=r and not adj[r]>>v&1]
            internal=[sum(1<<j for j,b in enumerate(private) if adj[a]>>b&1) for a in private]
            ct=[sum(1<<j for j,b in enumerate(private) if adj[a]>>b&1) for a in order]
            old_indices.append(index[(len(private),*internal,*ct)])
        expected={tuple(sorted((old_indices[i],old_indices[j]))) for i,j in
                  (map(int,line.split()) for line in (PRODUCER/'failures.txt').read_text().splitlines())}
        assert failed==expected
        compared=True
    (SCRATCH/'pair-profiles-and-failures.txt').write_text(run.stdout)
    return {'side_profiles_independently_recomputed':len(keys),'unique_profiles':summary[1],
            'all_256_entries_per_profile':True,'core_boundary_states':len(core),
            'unordered_side_pairs_checked':len(keys)*(len(keys)+1)//2,
            'failed_side_pairs':len(failed),'producer_failure_relation_exactly_matches':compared,
            'pair_output_sha256':sha256(run.stdout.encode()).hexdigest()},keys,failed

def peeling(retained,sides,keys,failed):
    types={s:roots(adj) for s,adj in retained.items()};support=defaultdict(set)
    for i,j in failed:
        for a,r,_ in sides[keys[i]]:
            for b,t,_ in sides[keys[j]]:
                support[a,r].add(b);support[b,t].add(a)
    alive=set(types);iterations=[]
    while True:
        nxt={s for s in alive if all(support[s,r]&alive for r in types[s])}
        iterations.append([len(alive),len(nxt)])
        if nxt==alive:break
        alive=nxt
    assert len(alive)==4
    records=[]
    for s in sorted(alive):
        adj=retained[s];rr=sorted(types[s]);assert len(adj)==11 and len(rr)==2
        r,q=rr;assert adj[r]>>q&1 and types[s][r]==q and types[s][q]==r
        shared=[v for v in range(11) if (adj[r]&adj[q])>>v&1]
        assert len(shared)==2
        spike_r=next(v for v in range(11) if adj[r]>>v&1 and v!=q and v not in shared)
        spike_q=next(v for v in range(11) if adj[q]>>v&1 and v!=r and v not in shared)
        assert spike_r!=spike_q
        records.append({'graph6':s,'order':11,'P3_roots':rr,'middle_map':types[s],
                        'universal_leaves_in_link':shared,'exterior_spikes':[spike_r,spike_q],
                        'spike_edge':bool(adj[spike_r]>>spike_q&1),
                        'surviving_supports':{r:sorted(support[s,r]&alive) for r in rr}})
    flags={r['graph6']:r['spike_edge'] for r in records}
    assert Counter(flags.values())=={False:3,True:1}
    assert all(flags[s]==flags[t] for s in alive for r in types[s] for t in support[s,r]&alive)
    return {'peeling_iterations':iterations,'surviving_types':records,
            'all_survivors_order_eleven':True,'exactly_two_adjacent_P3_roots_per_survivor':True,
            'other_root_is_path_middle':True,'pair_support_separates_spike_flags':True}

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--geng',type=Path,required=True)
    ap.add_argument('--cxx',default='c++');ap.add_argument('--reuse-catalog',action='store_true')
    args=ap.parse_args();started=time.monotonic()
    if args.reuse_catalog:
        saved=json.loads((SCRATCH/'catalog.json').read_text());result=saved['summary']
        retained={s:decode(s) for s in saved['retained']}
        sides={tuple(row['key']):[(s,r,tuple(o)) for s,r,o in row['origins']] for row in saved['sides']}
    else:result,retained,sides=catalog(args.geng,args.cxx)
    pairs,keys,failed=pair_layer(sides,args.cxx);peeled=peeling(retained,sides,keys,failed)
    result.update(pair_check=pairs,global_pruning=peeled,
                  status='Independent singleton, labeling, pair-support and global pruning check passed',
                  formal_verification='None: no Lean or Rocq theorem checked',
                  enumeration_limit='Connected component coverage through11 relies on nauty geng; singleton witnesses and pair arithmetic are independently checked.',
                  generator_command='geng -cq -d2 -D4 n, n=5,...,11',
                  geng_binary_sha256=sha256(args.geng.read_bytes()).hexdigest(),
                  python=platform.python_version(),
                  compiler=subprocess.check_output([args.cxx,'--version'],text=True).splitlines()[0],
                  source_sha256={p.name:sha256(p.read_bytes()).hexdigest() for p in
                                  (Path(__file__),HERE/'singleton.cpp',HERE/'pairs.cpp',PRODUCER/'root-data.json',PRODUCER/'failures.txt') if p.exists()},
                  elapsed_seconds=round(time.monotonic()-started,3))
    (HERE/'results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
