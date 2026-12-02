#!/usr/bin/env python3
"""Independent reconstruction and certificate transport for the K4 sector.

No imports from four-centers/check.py or any incidence producer.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations,permutations,product
import json
from pathlib import Path
import time

HERE=Path(__file__).resolve().parent
INPUT=HERE.parent/'four-centers/witnesses.json'
NAMES=('HCrfbo{','J?BF@w{u@s?','J?Bcv@[MVC?')
CENTERS=tuple(range(4))
PAIRS=tuple(combinations(CENTERS,2))

def edge(a,b):return tuple(sorted((a,b)))
def decode(s):
    n=ord(s[0])-63;assert 0<=n<=62 and len(s)==1+(n*(n-1)//2+5)//6
    adj=[0]*n;k=0
    for b in range(n):
        for a in range(b):
            if (ord(s[1+k//6])-63)>>(5-k%6)&1:adj[a]|=1<<b;adj[b]|=1<<a
            k+=1
    return adj

def neighbors(adj,r):return {v for v in range(len(adj)) if adj[r]>>v&1}
def encode(n,ee):
    result=0
    for p in combinations(range(n),2):result=(result<<1)|(p in ee)
    return result

def decode_edges(n,code):
    pairs=list(combinations(range(n),2));L=len(pairs)
    return {e for i,e in enumerate(pairs) if code>>(L-1-i)&1}

def site_types():
    sites={};triangles_by_type={};origins={}
    for name in NAMES:
        adj=decode(name);n=len(adj)
        triangles=[t for t in combinations(range(n),3) if all(adj[a]>>b&1 for a,b in combinations(t,2))]
        assert triangles;triangles_by_type[name]=len(triangles)
        for t in triangles:
            assert all(adj[r].bit_count()==4 for r in t)
            for r in t:
                common=neighbors(adj,r)
                assert sum(bool(adj[a]>>b&1) for a,b in combinations(common,2))==1
            for roots in permutations(t):
                groups=[sorted(neighbors(adj,r)-set(roots)) for r in roots]
                assert all(len(g)==2 for g in groups) and len(set().union(*map(set,groups)))==6
                private=sorted(set(range(n))-set(roots)-set().union(*map(set,groups)))
                assert len(private) in (0,2)
                for flips in product((0,1),repeat=3):
                    tips=tuple(v for g,f in zip(groups,flips) for v in (g[::-1] if f else g))
                    choices=[]
                    for p in permutations(private):
                        labels=tips+p
                        ee={e for e in combinations(range(len(labels)),2) if adj[labels[e[0]]]>>labels[e[1]]&1}
                        choices.append((encode(len(labels),ee),p,ee))
                    code,p,ee=min(choices,key=lambda r:(r[0],r[1]));key=(len(private),code)
                    sites[key]=ee
                    origins.setdefault(key,(name,roots,tips,p))
    options=[{'private':p,'edges':sites[p,c],'origin':origins[p,c]} for p,c in sorted(sites)]
    # Reconstruct each full rooted link from the independent extracted site.
    for row in options:
        name,roots,tips,private=row['origin'];adj=decode(name);labels=tips+private
        expected={edge(roots[i],roots[j]) for i,j in combinations(range(3),2)}
        expected|={edge(roots[i],tips[2*i+j]) for i in range(3) for j in range(2)}
        expected|={edge(labels[a],labels[b]) for a,b in row['edges']}
        actual={e for e in combinations(range(len(adj)),2) if adj[e[0]]>>e[1]&1}
        assert expected==actual
    return options,triangles_by_type

@lru_cache(None)
def labels(center,private):
    tips=[]
    for other in CENTERS:
        if other!=center:
            start=4+2*PAIRS.index(edge(center,other));tips.extend((start,start+1))
    return tuple(tips)+tuple(16+2*center+i for i in range(private))

def model(options,row):
    ee=set(PAIRS)
    for c,i in enumerate(row):
        site=options[i];vv=labels(c,site['private'])
        ee|={edge(c,v) for v in vv}
        ee|={edge(vv[a],vv[b]) for a,b in site['edges']}
    return ee

def target_triangles(ee,V):
    adjacency={v:set() for v in V}
    for a,b in ee:adjacency[a].add(b);adjacency[b].add(a)
    targets=set()
    for c in CENTERS:
        assert len(adjacency[c]) in (9,11)
        for a,b in combinations(sorted(adjacency[c]),2):
            if b in adjacency[a]:targets.add(tuple(sorted((c,a,b))))
    return adjacency,targets

def check_certificate(ee,packing,cover,upper=False):
    ee=set(ee);packing=list(map(tuple,packing));cover=set(map(tuple,cover));V={v for e in ee for v in e}
    assert packing and cover<=ee and len(cover)<=2*len(packing)
    used=set()
    for t in packing:
        assert len(set(t))==3
        te=set(combinations(sorted(t),2));assert te<=ee and not te&used;used|=te
    marked={e for e in ee if set(e)&set(CENTERS)}
    assert marked and used-marked<=cover
    adj,targets=target_triangles(ee,V)
    assert all(set(combinations(t,2))&cover for t in targets)
    private=sum(len(adj[c])-9 for c in CENTERS)
    assert len(V)==16+private and len(marked)==30+private
    membership={v:{c for c in CENTERS if v in adj[c]} for v in V-set(CENTERS)}
    unseen={e for e in combinations(sorted(V-set(CENTERS)),2) if not membership[e[0]]&membership[e[1]]}
    assert not unseen&ee
    if upper:
        _,larger_targets=target_triangles(ee|unseen,V)
        assert larger_targets==targets
        assert all(set(combinations(t,2))&cover for t in larger_targets)
    return len(unseen),len(packing),len(cover),len(V)

def group_moves(options):
    index={(site['private'],encode(6+site['private'],site['edges'])):i for i,site in enumerate(options)}
    moves=[]
    for sigma in permutations(CENTERS):
        for flips in product((0,1),repeat=6):
            vertex={c:sigma[c] for c in CENTERS}
            for e,(a,b) in enumerate(PAIRS):
                dest=PAIRS.index(edge(sigma[a],sigma[b]))
                for tip in range(2):vertex[4+2*e+tip]=4+2*dest+(tip^flips[e])
            transforms=[]
            for old in CENTERS:
                new=sigma[old];table=[]
                for site in options:
                    oldlabels=labels(old,site['private']);newlabels=labels(new,site['private']);inv={v:i for i,v in enumerate(newlabels)}
                    local={i:inv[vertex[v]] for i,v in enumerate(oldlabels[:6])}
                    local|={6+j:6+j for j in range(site['private'])}
                    choices=[]
                    for private_flip in range(1 if not site['private'] else 2):
                        perm=dict(local)
                        if private_flip:perm[6],perm[7]=perm[7],perm[6]
                        es={edge(perm[a],perm[b]) for a,b in site['edges']}
                        choices.append((encode(len(oldlabels),es),private_flip))
                    code,private_flip=min(choices)
                    key=(site['private'],code);assert key in index
                    table.append((index[key],private_flip))
                transforms.append(table)
            moves.append((sigma,vertex,transforms))
    assert len(moves)==1536
    return moves

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--witnesses',type=Path,default=INPUT)
    parser.add_argument('--output',type=Path,help='optional run record destination')
    args=parser.parse_args();started=time.monotonic()
    options,link_triangles=site_types();moves=group_moves(options)
    print(f'Independent site patterns: {len(options)}; ordered configurations: {len(options)**4}.',flush=True)
    witnesses=json.loads(args.witnesses.read_text());assert len(witnesses)==188
    covered={};sizes=Counter();unseen_counts=Counter();orders=Counter();zero_defect=True
    for owner,w in enumerate(witnesses):
        row=tuple(w['model']);assert len(row)==4 and all(0<=i<len(options) for i in row)
        base=model(options,row);unseen,np,nx,n=check_certificate(base,w['packing'],w['cover'],upper=True)
        assert w['all_center_spokes'];sizes[np,nx]+=1;unseen_counts[unseen]+=1;orders[n]+=1
        zero_defect &= nx==2*np
        for sigma,tipmap,tables in moves:
            out=[None]*4;private_flips={}
            for old,i in enumerate(row):
                new=sigma[old];j,flip=tables[old][i];out[new]=j;private_flips[new]=flip
            out=tuple(out)
            if out in covered:
                assert covered[out]==owner
                continue
            image=dict(tipmap)
            for old,i in enumerate(row):
                for bit in range(options[i]['private']):
                    image[16+2*old+bit]=16+2*sigma[old]+(bit^private_flips[sigma[old]])
            newbase=model(options,out)
            assert {edge(image[a],image[b]) for a,b in base}==newbase
            packing=[tuple(image[v] for v in t) for t in w['packing']]
            cover=[edge(image[a],image[b]) for a,b in w['cover']]
            check_certificate(newbase,packing,cover)
            covered[out]=owner
    assert len(covered)==len(options)**4
    result={'date':'2026-12-02','status':'Independent four-center configuration and certificate check passed',
            'input_link_types':list(NAMES),'link_triangle_counts':link_triangles,
            'site_patterns':len(options),'site_patterns_by_private_order':dict(Counter(s['private'] for s in options)),
            'ordered_configurations':len(covered),'positive_orbit_representatives':len(witnesses),
            'explicit_global_symmetry_maps_per_representative':len(moves),
            'transported_labelled_certificates_checked':len(covered),
            'packing_cover_histogram':{str(k):v for k,v in sorted(sizes.items())},
            'representative_orders':dict(orders),'invisible_edge_counts':dict(unseen_counts),
            'all_representatives_have_zero_defect':zero_defect,
            'scope':'Local K4 four-center reduction conditional on the separately audited three-type incidence classification and complete center links. All configurations and unknown center-invisible edges are covered.',
            'formal_verification':'None: no Lean or Rocq theorem checked',
            'source_sha256':{'verify.py':sha256(Path(__file__).read_bytes()).hexdigest(),
                             'witnesses.json':sha256(args.witnesses.read_bytes()).hexdigest()},
            'elapsed_seconds':round(time.monotonic()-started,3)}
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
