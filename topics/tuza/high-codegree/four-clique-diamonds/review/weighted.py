"""Rebuild both axes, check every rejected rim, and validate all literal two-center reductions."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path
import argparse
import gzip
import json
import sys

HERE=Path(__file__).resolve().parent
from importlib.util import spec_from_file_location, module_from_spec
spec=spec_from_file_location('hall_baseline', HERE.parent/'bad-pairs/verify.py')
baseline_module=module_from_spec(spec)
spec.loader.exec_module(baseline_module)
FIVE=baseline_module.FIVE
graph_from_graph6=baseline_module.graph_from_graph6
neighborhood=baseline_module.neighborhood
edges_in=baseline_module.edges_in
edge_images=baseline_module.edge_images
min_private=baseline_module.min_private
closed_from_source=baseline_module.closed_from_source
forced=baseline_module.forced
verify_certificate=baseline_module.verify_certificate
from tight import demand,star,check as check_tight
M=(59,62,185,220)
EID={e:1<<k for k,e in enumerate(combinations(range(17),2))}
TID={t:sum(EID[e] for e in combinations(t,2)) for t in combinations(range(17),3)}


def require(test,msg):
    if not test:raise ValueError(msg)


def graph6(E,n):
    bits=''.join('1' if (a,b) in E else '0' for b in range(n) for a in range(b))
    padded=bits+'0'*(-len(bits)%6)
    return chr(n+63)+''.join(chr(63+int(padded[i:i+6],2)) for i in range(0,len(bits),6))


def read_jsonl(p):
    with (gzip.open(p,'rt') if p.suffix=='.gz' else p.open()) as f:
        yield from map(json.loads,f)


def masks(code):
    n,G=graph_from_graph6(code)
    ts=[set(t) for t in combinations(range(n),3) if edges_in(t)<=G]
    return G,tuple(sum(1<<j for j,t in enumerate(ts) if v in t) for v in range(n))


@cache
def root(code,z):
    n,G=graph_from_graph6(code)
    common=sorted(neighborhood(G,z))
    if len(common)!=5 or len(edges_in(common)&G)!=5:return None
    raw=sum(1<<j for j,(a,b) in enumerate(FIVE) if (common[a],common[b]) in G)
    m,orders=edge_images(raw)
    if m not in M:return None
    priv=tuple(sorted(set(range(n))-{z}-set(common)))
    private_mask=sum(1<<j for j,(a,b) in enumerate(FIVE)
                     if b<len(priv) and (priv[a],priv[b]) in G)
    frames={}
    for perm in orders:
        Q=tuple(common[i] for i in perm)
        contacts=tuple(sum(1<<j for j,w in enumerate(priv) if tuple(sorted((q,w))) in G) for q in Q)
        k=min_private((private_mask,*contacts))
        frames[k]=(code,z,Q,priv)
    return m,frames


def source_axes(pairs,baseline,quarter,certificates):
    # Both orientations are stored with an original source witness for their exact closed stars.
    axes={k:defaultdict(dict) for k in ('bad','ordinary','tight')}
    roots={k:defaultdict(set) for k in axes}
    single=Counter()
    def add(label,code,z):
        res=root(code,z)
        if res is None:return
        m,frames=res
        roots[label][m].add(min(frames))
        if label=='bad':
            key=min(frames);axes[label][m][key]=frames[key]
        else:axes[label][m].update(frames)
    for code,stage,cert in read_jsonl(baseline):
        n,G=graph_from_graph6(code)
        if stage=='packing':
            verify_certificate(G|{(v,n) for v in range(n)},*cert,{n},saturation=True)
            single['baseline']+=1
        else:
            require(stage=='NO' and cert is None,'unknown baseline input status')
            _,incs=masks(code)
            for z,inc in enumerate(incs):
                if inc.bit_count()==5:add('bad',code,z)
    for raw in read_jsonl(quarter):
        if len(raw)==3:
            code,flags,cert=raw
            stage='packing' if cert is not None else 'NO'
        else:
            code,flags,stage,cert=raw
        n,G=graph_from_graph6(code)
        if stage=='packing':
            verify_certificate(G|{(v,n) for v in range(n)},*cert,{n},saturation=True)
            single[n]+=1
        else:
            require(stage=='NO' and cert is None and n>=9,'unhandled disconnected case')
            for z in range(n):
                if flags>>z&1:add('ordinary',code,z)
    fail=check_tight(pairs)  # Independently replay the four failed tight sites first.
    bad={tuple(q[c]) for i,c,q,deficit in fail}
    selected=set()
    for q in pairs:
        a,b=map(tuple,q)
        if all(demand(s)[:2]==(11,0) for s in (a,b)):
            selected.update((a,b))
    with gzip.open(certificates/'tight-sites.json.gz','rt') as f:
        published=list(map(tuple,json.load(f)))
    require(published==sorted(selected),'sealed tight-site list differs')
    published=json.loads((certificates/'tight-exclusions.json').read_text())
    expected={i for i,c,q,d in fail}
    require({r[0] for r in published}==expected and len(published)==4,'public tight literal coverage')
    from tight import check_literal
    for key,q,P,X in published:
        require(q==list(map(list,pairs[key])),'public tight literal row mismatch')
        check_literal(q,P,X)
    count=0
    for s in selected-bad:
        E=star(s,0);vs=sorted(neighborhood(E,0))
        require(vs==list(range(1,12)),'unexpected private slots')
        L={(a-1,b-1) for a,b in E if a in vs and b in vs}
        code=graph6(L,11);G,at=masks(code)
        require(G==L and at[0].bit_count()==6,'round trip for tight graph6')
        red=[i for i,r in enumerate(at) if r.bit_count()==5]
        possible={v for v in red if root(code,v)}
        if not possible:continue
        flags=set()
        for k in range(1,len(red)+1):
            for S in combinations(red,k):
                active=possible.intersection(S)
                if not active:continue
                hits=0
                for v in S:hits|=at[v]
                for r in (0,1):
                    cap=(hits|(at[0] if r else 0)).bit_count()
                    base=6*r+2*k
                    require(base<=cap,'supposed good site fails baseline')
                    if 4*cap<4*base+len(active):flags.update(active)
        if flags:count+=1
        for z in flags:add('tight',code,z)
    print('canonical rooted axes',{label:{m:len(rows[m]) for m in M} for label,rows in roots.items()},flush=True)
    print('single-center reductions',dict(single),'vulnerable tight sites',count,flush=True)
    require(count==1391,'unexpected tight susceptible-site count')
    return axes


def make_axis(c,m,entries):
    rim=[(a+2,b+2) for h,(a,b) in enumerate(FIVE) if m>>h&1]
    data=[]
    for site,origin in sorted(entries.items()):
        V,E=closed_from_source(c,site,origin)
        one = forced((m,site,(0,)*6) if c==0 else (m,(0,)*6,site))
        require(neighborhood(one,c)|{c}==V and (one&edges_in(V))==E,'wrong rooted encoding')
        E=frozenset(E)
        edges=sum(EID[e] for e in E)
        spokes=sum(EID[e] for e in E if c in e)
        centered=tuple(TID[tuple(sorted((c,a,b)))] for a,b in E if c not in (a,b))
        # Every edge inside the link is a triangle at the center.
        pages=tuple(sum(1<<v for v in neighborhood(E,a)&neighborhood(E,b)) for a,b in rim)
        data.append((edges,spokes,centered,pages))
    return data


def scan(m,A,B,archive):
    history=Counter();book=0
    with gzip.open(archive,'rt') as handle:
        lines=iter(map(json.loads,handle))
        record=next(lines,None)
        for i,(ae,am,at,ap) in enumerate(A):
            for j,(be,bm,bt,bp) in enumerate(B):
                idx=i*len(B)+j
                if any((x|y).bit_count()>5 for x,y in zip(ap,bp)):
                    book+=1
                    continue
                require(record is not None and idx==record[0],f'case mismatch {archive.name} {idx}')
                _,P,X=record
                covered=used=0
                for e in X:
                    eb=EID[tuple(e)]
                    require(not covered&eb,'duplicate selected edge')
                    covered|=eb
                for t in P:
                    tb=TID[tuple(t)]
                    require(not used&tb,'packing shares edge')
                    used|=tb
                marks=used&~covered
                require((used|covered)&~(ae|be)==0,'nonedge or triangle missing')
                require(P and marks and not marks&~(am|bm) and len(X)<=2*len(P),'unsafe mark or budget')
                # An unselected spent spoke can occur only in its own complete
                # link, or its identified component in the disconnected case.
                require(all(not (u&marks) or (u&covered) for u in at) and
                        all(not (u&marks) or (u&covered) for u in bt),'uncovered triangle')
                history[(len(P),len(X))]+=1
                record=next(lines,None)
        require(record is None,'extra case')
    print(archive.name,'axes',len(A),len(B),'book',book,'literals',sum(history.values()),
          'budgets',dict(sorted(history.items())),flush=True)
    return book,sum(history.values())


def review(pairs,args):
    axes=source_axes(pairs,args.baseline,args.quarter,args.certificates)
    totals=Counter()
    for m in M:
        A=make_axis(0,m,axes['bad'][m])
        for label in ('ordinary','tight'):
            B=make_axis(1,m,axes[label][m])
            b,p=scan(m,A,B,args.certificates/f'{label}-{m}.jsonl.gz')
            totals['book']+=b;totals['literals']+=p
    print('totals',dict(totals),flush=True)
    require(totals['literals']==205314,'unexpected literal count')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificates',type=Path)
    g=parser.add_mutually_exclusive_group(required=True)
    g.add_argument('--survivors',type=Path)
    g.add_argument('--tight-root',type=Path)
    parser.add_argument('--baseline',type=Path,default=HERE.parent/'bad-pairs/input.jsonl')
    parser.add_argument('--quarter',type=Path,help='optional replacement for certificates/vulnerable.jsonl.gz')
    a=parser.parse_args()
    if a.quarter is None:a.quarter=a.certificates/'vulnerable.jsonl.gz'
    if a.survivors:
        review(json.loads(a.survivors.read_text()),a)
    else:
        from tempfile import TemporaryDirectory
        root=a.tight_root.resolve()
        sys.path.insert(0,str(root/'review'))
        sys.path.insert(0,str(root.parent/'missing-fork'))
        from catalogue import MISSING,check as check_domain
        from replay import compare_sites
        with TemporaryDirectory() as temp:
            tmp=Path(temp)
            _,_,exc=compare_sites('c++',tmp,'k23',tuple(sorted(MISSING)),root/'certificates/core-templates.txt.gz')
            check_domain(tmp/'sites.txt',exc,None,inspect_survivors=lambda ps:review(ps,a))
if __name__=='__main__':main()
