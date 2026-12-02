"""Independent fixed-angle three-center generation and positive replay."""
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import time

HERE=Path(__file__).resolve().parent
NAMES=('J?B@xzoyEo?','J?bFF`wN?{?')
ANGLE={NAMES[0]:(0,5),NAMES[1]:(0,4)}
PAIR_GROUP={(0,1):tuple(range(3,6)),(0,2):tuple(range(6,9)),(1,2):tuple(range(9,12))}

def edge(a,b):return tuple(sorted((a,b)))
def decode(s):
    n=ord(s[0])-63;adj=[0]*n;k=0
    for b in range(n):
        for a in range(b):
            if (ord(s[1+k//6])-63)>>(5-k%6)&1:adj[a]|=1<<b;adj[b]|=1<<a
            k+=1
    return tuple(adj)

def neighbors(adj,r):return tuple(v for v in range(len(adj)) if adj[r]>>v&1)
def adjacent(edges):
    adj=[0]*21
    for a,b in edges:adj[a]|=1<<b;adj[b]|=1<<a
    return tuple(adj)

@lru_cache(None)
def canonical(adj):
    groups={m:[] for m in range(1,7)}
    for v in range(3,21):
        mask=sum(1<<c for c in range(3) if adj[c]>>v&1)
        assert mask in groups;groups[mask].append(v)
    assert all(len(v)==3 for v in groups.values())
    initial=((0,),(1,),(2,),*(tuple(groups[m]) for m in range(1,7)))
    def refine(partition):
        while True:
            masks=[sum(1<<v for v in cell) for cell in partition];out=[]
            for cell in partition:
                buckets=defaultdict(list)
                for v in cell:buckets[tuple((adj[v]&m).bit_count() for m in masks)].append(v)
                out.extend(tuple(sorted(buckets[s])) for s in sorted(buckets))
            out=tuple(out)
            if out==partition:return out
            partition=out
    def visit(partition):
        partition=refine(partition)
        i=next((i for i,c in enumerate(partition) if len(c)>1),None)
        if i is None:
            order=tuple(c[0] for c in partition);code=0
            for b in range(21):
                for a in range(b):code=(code<<1)|((adj[order[a]]>>order[b])&1)
            return code,order
        cell=partition[i]
        return min(visit(partition[:i]+((v,),tuple(w for w in cell if w!=v))+partition[i+1:]) for v in cell)
    return visit(initial)

def check_certificate(base,packing,cover,marked=None):
    base=set(base);cover=set(map(tuple,cover));packing=list(map(tuple,packing))
    assert cover<=base and len(cover)<=2*len(packing)
    stars={e for e in base if set(e)&{0,1,2}}
    assert len(stars)==30
    used=set()
    for t in packing:
        assert len(set(t))==3
        te=set(combinations(sorted(t),2));assert te<=base and not te&used;used|=te
    assert used-stars<=cover
    adj=adjacent(base);targets=set()
    for c in range(3):
        nn=neighbors(adj,c);assert len(nn)==11
        for a,b in combinations(nn,2):
            if adj[a]>>b&1:targets.add(tuple(sorted((c,a,b))))
    assert len(base)==75 and len(targets)==55
    assert all(set(combinations(t,2))&cover for t in targets)
    if marked is not None:
        marked=set(map(tuple,marked));assert marked and marked<=stars and used-marked<=cover
    membership={v:sum(1<<c for c in range(3) if adj[c]>>v&1) for v in range(3,21)}
    extra={e for e in combinations(range(3,21),2) if not membership[e[0]]&membership[e[1]]}
    assert len(extra)==54 and not extra&base
    upper=base|extra;upper_adj=adjacent(upper);upper_targets=set()
    for c in range(3):
        for a,b in combinations(neighbors(upper_adj,c),2):
            if upper_adj[a]>>b&1:upper_targets.add(tuple(sorted((c,a,b))))
    assert upper_targets==targets
    assert all(set(combinations(t,2))&cover for t in upper_targets)
    return len(packing),len(cover)

def supplied_models():
    models={};sizes=Counter()
    rows=json.loads((HERE/'certificates.json').read_text())
    for row in rows:
        base=set(map(tuple,row['edges']))
        sizes[check_certificate(base,row['packing'],row['cover'],row['marked'])]+=1
        code,order=canonical(adjacent(base));assert code not in models
        models[code]=dict(row,order=order)
    assert len(models)==368
    return models,sizes

def generate_models(final_glues):
    graphs={s:decode(s) for s in NAMES};oriented=defaultdict(set)
    for a,b,p in final_glues:
        a=tuple(a);b=tuple(b);p=tuple(p)
        oriented[a].add((b,p));oriented[b].add((a,tuple(p.index(i) for i in range(4))))
    point=defaultdict(set)
    for a,rows in oriented.items():
        ca=neighbors(graphs[a[0]],a[1])
        for b,p in rows:
            cb=neighbors(graphs[b[0]],b[1])
            for i,v in enumerate(ca):point[a,b,v,cb[p[i]]].add(p)
    models={};raw=Counter()
    for s0 in NAMES:
        g0=graphs[s0];a,b=ANGLE[s0]
        for a,b in ((a,b),(b,a)):
            assert g0[a]>>b&1 and not g0[a]&g0[b]
            ca=neighbors(g0,a);cb=neighbors(g0,b)
            e01=sorted(set(ca)-{b});e02=sorted(set(cb)-{a})
            priv0=sorted(set(range(11))-{a,b}-set(e01)-set(e02))
            image0={a:1,b:2}|{v:3+i for i,v in enumerate(e01)}|{v:6+i for i,v in enumerate(e02)}|{v:12+i for i,v in enumerate(priv0)}
            assert len(image0)==11 and len(priv0)==3
            for (s1,r1),p01 in oriented[s0,a]:
                g1=graphs[s1];c1=neighbors(g1,r1);b1=c1[p01[ca.index(b)]]
                e12=sorted(set(neighbors(g1,b1))-{r1})
                image1={r1:0}|{c1[p01[i]]:image0[v] for i,v in enumerate(ca)}|{v:9+i for i,v in enumerate(e12)}
                private1=sorted(set(range(11))-set(image1));assert len(private1)==3
                image1|={v:15+i for i,v in enumerate(private1)}
                for (s2,r2),p02 in oriented[s0,b]:
                    g2=graphs[s2];c2=neighbors(g2,r2);b2=c2[p02[cb.index(a)]]
                    for p12 in point[(s1,b1),(s2,b2),r1,r2]:
                        image2={r2:0}|{c2[p02[i]]:image0[v] for i,v in enumerate(cb)}
                        c12=neighbors(g1,b1);c21=neighbors(g2,b2)
                        for i,v in enumerate(c12):
                            w=c21[p12[i]];target=image1[v]
                            assert w not in image2 or image2[w]==target
                            image2[w]=target
                        private2=sorted(set(range(11))-set(image2));assert len(private2)==3
                        image2|={v:18+i for i,v in enumerate(private2)}
                        base=set()
                        for center,(graph,image) in enumerate(((g0,image0),(g1,image1),(g2,image2))):
                            assert len(set(image.values()))==11 and center not in image.values()
                            base|={edge(center,image[v]) for v in range(11)}
                            base|={edge(image[v],image[w]) for v,w in combinations(range(11),2) if graph[v]>>w&1}
                        adj=adjacent(base)
                        for center,(graph,image) in enumerate(((g0,image0),(g1,image1),(g2,image2))):
                            assert set(neighbors(adj,center))==set(image.values())
                            assert all(bool(adj[image[v]]>>image[w]&1)==bool(graph[v]>>w&1) for v,w in combinations(range(11),2))
                        raw[s0]+=1;key=tuple(sorted(base));assert key not in models or models[key]==s0;models[key]=s0
    return models,raw

def run(final):
    supplied,sizes=supplied_models()
    assert len(final)==3192
    models,raw=generate_models(final);seen=set();sector_codes=defaultdict(set);transported=0;missing=[]
    for base in sorted(models):
        code,order=canonical(adjacent(base))
        if code not in supplied:missing.append(base);continue
        row=supplied[code];image=dict(zip(row['order'],order))
        assert all(image[c]==c for c in range(3))
        assert {edge(image[a],image[b]) for a,b in row['edges']}==set(base)
        packing=[tuple(image[v] for v in t) for t in row['packing']]
        cover=[edge(image[a],image[b]) for a,b in row['cover']]
        marked=[edge(image[a],image[b]) for a,b in row['marked']]
        check_certificate(base,packing,cover,marked);transported+=1;seen.add(code);sector_codes[models[base]].add(code)
    assert not missing and seen==set(supplied)
    assert [len(sector_codes[s]) for s in NAMES]==[24,344]
    return {'raw_glue_combinations':dict(raw),'distinct_labelled_models':len(models),
            'center_fixed_colored_graph_classes':len(seen),'supplied_positive_classes':len(supplied),
            'all_generated_models_covered':True,'all_supplied_classes_regenerated':True,
            'transported_certificates_directly_checked':transported,
            'sector_class_counts':{s:len(sector_codes[s]) for s in NAMES},
            'packing_cover_sizes':{str(k):v for k,v in sorted(sizes.items())},
            'optional_invisible_edges_checked_per_model':54,
            'full_three_center_star_targets_per_model':55,
            'all_witnesses_have_nonpositive_budget':True}
