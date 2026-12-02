"""Portable independent full-singleton and triangle-glue pruning replay."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent

def decode(s):
    n=ord(s[0])-63;assert 0<=n<=62 and len(s)==1+(n*(n-1)//2+5)//6
    adj=[0]*n;k=0
    for b in range(n):
        for a in range(b):
            if (ord(s[1+k//6])-63)>>(5-k%6)&1:adj[a]|=1<<b;adj[b]|=1<<a
            k+=1
    return adj

def edges(adj):return [(a,b) for a,b in combinations(range(len(adj)),2) if adj[a]>>b&1]
def neighbors(adj,r):return [v for v in range(len(adj)) if adj[r]>>v&1]
def H_code(adj,r):return sum(1<<i for i,(a,b) in enumerate(combinations(neighbors(adj,r),2)) if adj[a]>>b&1)

def necessary(adj):
    return (not any(row.bit_count()==4 and any(adj[v]&row for v in range(len(adj)) if row>>v&1) for row in adj)
            and not any((adj[a]&adj[b]).bit_count()>=3 for a,b in edges(adj)))

def compile_source(cxx,source,target):
    subprocess.run([cxx,'-std=c++17','-O3',str(source),'-o',str(target)],check=True,capture_output=True,text=True)

def verify_singleton(adj,T,M,Q):
    n=len(adj);ee=edges(adj)
    triangles=[t for t in combinations(range(n),3) if all(adj[a]>>b&1 for a,b in combinations(t,2))]
    assert T>>len(triangles)==0 and M>>len(ee)==0 and Q>>n==0
    used=set();count=0
    for i,t in enumerate(triangles):
        if T>>i&1:
            te=set(combinations(t,2));assert not te&used;used|=te;count+=1
    matching=[e for i,e in enumerate(ee) if M>>i&1];occupied=[v for e in matching for v in e]
    assert matching and len(set(occupied))==len(occupied) and not set(matching)&used
    assert count+Q.bit_count()<=len(matching)
    # The portable domain uses FULL-component coverage, not only packed spokes.
    assert all(e in used or e in matching or any(Q>>v&1 for v in e) for e in ee)
    return bool(T)

def catalog(geng,cxx):
    selected={};coverage=[]
    for n in range(3,12):
        records=subprocess.check_output([str(geng),'-cq','-d2','-D4',str(n)],text=True).splitlines();count=0
        for s in records:
            adj=decode(s);assert len(adj)==n and all(2<=a.bit_count()<=4 for a in adj)
            if necessary(adj):selected[s]=adj;count+=1
        coverage.append({'order':n,'generated':len(records),'structurally_selected':count})
    with tempfile.TemporaryDirectory(prefix='independent-four-domain-') as tmp:
        binary=Path(tmp)/'singletons';compile_source(cxx,HERE/'singleton.cpp',binary)
        run=subprocess.run([str(binary)],input=''.join(f'{len(a)} {s}\n' for s,a in selected.items()),
                           text=True,capture_output=True,check=True)
    types={};seen=set();ordinary=augmented=0;small=Counter()
    for line in run.stdout.splitlines():
        row=line.split();tag,n,s=row[:3];assert s in selected and s not in seen;seen.add(s)
        adj=selected[s];assert len(adj)==int(n)
        if tag=='P':
            extra=verify_singleton(adj,*map(int,row[3:]));augmented+=extra;ordinary+=not extra
            if len(adj)<=4:small[len(adj)]+=1
        else:assert tag=='R';types[s]=adj
    assert seen==set(selected)
    expected=json.loads((HERE/'pruning-data.json').read_text())['initial_component_types']
    assert sorted(types)==expected and len(types)==88 and augmented==3
    return {'coverage':coverage,'structural_candidates':len(selected),
            'ordinary_full_singleton_removals':ordinary,'components_after_ordinary_test':len(types)+augmented,
            'additional_full_triangle_packing_removals':augmented,'retained_types':len(types),
            'explicit_small_component_removals':dict(small),
            'retained_orders':dict(Counter(len(a) for a in types.values()))},types

def profiles(types,cxx):
    keys=[(s,r) for s in sorted(types) for r in range(len(types[s]))]
    # No packed side triangles in any two-center test in this simplified replay.
    text=''.join(f'{s} {r} 0\n' for s,r in keys)
    with tempfile.TemporaryDirectory(prefix='independent-four-profiles-') as tmp:
        binary=Path(tmp)/'profiles';compile_source(cxx,HERE/'profiles.cpp',binary)
        run=subprocess.run([str(binary)],input=text,text=True,capture_output=True,check=True)
    result={}
    for line in run.stdout.splitlines():
        row=line.split();s,r,d,independent=row[:4];r=int(r);d=int(d);values=list(map(int,row[4:]))
        cost=values[:64];nz=values[64];zero=set(zip(values[65::2],values[66::2]))
        assert len(values)==65+2*nz and len(zero)==nz and d==types[s][r].bit_count()
        assert bool(int(independent))==(H_code(types[s],r)==0)
        assert (s,r) not in result
        result[s,r]={'degree':d,'H':H_code(types[s],r),'cost':cost,'zero':zero}
    assert set(result)==set(keys)
    return keys,result

def canonical(a,b,p):
    p=tuple(p)
    if a>b:return b,a,tuple(p.index(i) for i in range(len(p)))
    return a,b,p

def maps(keys,profile,cxx):
    lines=[str(len(keys))]
    for key in keys:
        row=profile[key];line=[row['degree'],row['H'],*row['cost'],len(row['zero'])]
        for R,Q in sorted(row['zero']):line += [R,Q]
        lines.append(' '.join(map(str,line)))
    with tempfile.TemporaryDirectory(prefix='independent-four-maps-') as tmp:
        binary=Path(tmp)/'maps';compile_source(cxx,HERE/'maps.cpp',binary)
        run=subprocess.run([str(binary)],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True)
    kept=set();stats={}
    for line in run.stdout.splitlines():
        row=line.split();tag=row[0];v=list(map(int,row[1:]))
        if tag=='K':
            a,b,*p=v;assert len(p)==profile[keys[a]]['degree'] and sorted(p)==list(range(len(p)))
            item=canonical(keys[a],keys[b],p);assert item not in kept;kept.add(item)
        else:assert tag=='S';d,all_maps,retained=v;stats[d]={'compatible_before_certificates':all_maps,'retained':retained}
    assert len(kept)==sum(row['retained'] for row in stats.values())
    return kept,stats

def prune(types,keys,kept):
    rootid={key:i for i,key in enumerate(keys)};bytype=defaultdict(list)
    for i,(s,r) in enumerate(keys):bytype[s].append(i)
    wedgekeys=[(s,r,t) for s,r in keys for t in neighbors(types[s],r)]
    wid={w:i for i,w in enumerate(wedgekeys)};reverse=[wid[s,t,r] for s,r,t in wedgekeys]
    assert all(reverse[reverse[i]]==i for i in range(len(reverse)))
    ordered=sorted(kept);glues=[]
    for (s,r),(t,q),p in ordered:
        a=neighbors(types[s],r);b=neighbors(types[t],q)
        glues.append((rootid[s,r],rootid[t,q],tuple((wid[s,r,v],wid[t,q,b[p[i]]]) for i,v in enumerate(a))))
    remaining=list(range(len(glues)));alive=set(types);rounds=[]
    while True:
        opposite=[set() for _ in wedgekeys];seen=set()
        for k in remaining:
            a,b,pairs=glues[k];seen.update((a,b))
            for w,v in pairs:opposite[w].add(v);opposite[v].add(w)
        newalive={s for s in alive if all(r in seen for r in bytype[s])}
        @lru_cache(None)
        def closes(w,v):return any(reverse[z] in opposite[reverse[v]] for z in opposite[reverse[w]])
        new=[]
        for k in remaining:
            a,b,pairs=glues[k]
            if keys[a][0] in newalive and keys[b][0] in newalive and all(closes(*sorted((w,v))) for w,v in pairs):new.append(k)
        rounds.append({'maps_before':len(remaining),'maps_after':len(new),'types_after':len(newalive)})
        if new==remaining and newalive==alive:break
        remaining=new;alive=newalive
    final=[ordered[k] for k in remaining]
    expected=json.loads((HERE/'pruning-data.json').read_text())['final_glues']
    assert json.loads(json.dumps(final))==expected
    assert alive=={'J?B@xzoyEo?','J?bFF`wN?{?'} and len(final)==3192
    for s in alive:
        adj=types[s];assert len(adj)==11 and all(row.bit_count()==4 for row in adj)
        assert all(not adj[a]&adj[b] for a,b in edges(adj))
    return {'initial_types':len(types),'root_records':len(keys),'oriented_wedges':len(wedgekeys),
            'initial_glues':len(kept),'rounds':rounds,'final_glues':len(final),
            'final_types':sorted(alive),'regular_triangle_free_order_eleven':True},final

def run(geng,cxx='c++'):
    domain,types=catalog(geng,cxx);keys,profile=profiles(types,cxx)
    kept,stats=maps(keys,profile,cxx);pruning,final=prune(types,keys,kept)
    assert len(kept)==151308
    return {'component_domain':domain,'pair_profiles':{'root_records':len(keys),
             'independent_roots':sum(row['H']==0 for row in profile.values()),
             'pair_triangle_packings_used':False,'map_counts':stats},'triangle_consistency':pruning},final
