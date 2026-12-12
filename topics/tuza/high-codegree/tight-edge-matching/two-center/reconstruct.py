"""Reconstruct private-site triangles independently from each successful mixed core trace."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import json

TIP_EDGES=tuple(combinations(range(5),2))
RIMS=tuple((u,v) for u in range(5) for v in range(u+1,5) if (u<3)!=(v<3))
def boundary(t):return tuple(combinations(sorted(t),2))
def bits(m):
    while m:
        v=m&-m;yield v.bit_length()-1;m-=v
def incidence(e):return (1<<e[0])|(1<<e[1])
def old_core():
    E=tuple((a,b) for a,b in combinations(range(7),2) if a<2 or (a-2,b-2) in RIMS)
    T=tuple(tuple(t) for t in combinations(range(7),3) if set(boundary(t))<=set(E))
    return E,T
CE,CT=old_core()
@lru_cache(None)
def core_packing(mask):
    if not mask:return ()
    bit=mask&-mask
    es=dict(zip(CE,(1<<j for j in range(len(CE)))))
    for t in CT:
        q=sum(es[e] for e in boundary(t))
        if q&bit and q&mask==q:
            sub=core_packing(mask^q)
            if sub is not None:return (t,)+sub
    return None
@lru_cache(None)
def has_another_tight_spoke(row):
    mask,*contacts=row
    link={(0,j) for j in range(1,6)}|{(1+a,1+b) for a,b in RIMS}
    link.update((6+a,6+b) for j,(a,b) in enumerate(TIP_EDGES) if mask>>j&1)
    link.update((1+t,6+p) for t,inc in enumerate(contacts) for p in bits(inc))
    for neighbor in range(1,11):
        pages={b if neighbor==a else a for a,b in link if neighbor in (a,b)}
        if len(pages)==5 and len(link&set(combinations(sorted(pages),2)))==6:
            return True
    return False

@lru_cache(None)
def local(row,chosen,free,paid,target):
    # Local coordinates 0..4 are shared tips, 5..9 private vertices, and 10 the center.
    m,*par=row
    rimset={e for j,e in enumerate(RIMS) if chosen>>j&1}
    extra={(5+a,5+b) for j,(a,b) in enumerate(TIP_EDGES) if m>>j&1}
    extra.update((t,5+p) for t,mask in enumerate(par) for p in bits(mask))
    extra=tuple(sorted(extra));eix={e:1<<j for j,e in enumerate(extra)}
    all_edges=set(extra)|rimset;all_extra=(1<<len(extra))-1
    forced={e:[] for e in sorted(rimset)}
    optional=[]
    for t in combinations(range(10),3):
        e=set(boundary(t))
        if not e<=all_edges:continue
        used=sum(eix.get(k,0) for k in e)
        take=tuple(e&rimset)
        if take:forced[take[0]].append((used,t))
        else:optional.append((used,t))
    def noncenter(index,used,tris):
        rows=list(forced.values())
        if index<len(rows):
            for u,t in rows[index]:
                if not (u&used):
                    yield from noncenter(index+1,used|u,tris+(t,))
        else:
            def visit(j,active,ts):
                yield active,ts
                for k in range(j,len(optional)):
                    u,t=optional[k]
                    if not active&u:yield from visit(k+1,active|u,ts+(t,))
            yield from visit(0,used,tris)
    # A local matching is the precise set of centered triangles. Noncenter packing
    # edges are already bought. Each matching edge saves one, or two if its rim
    # was unavoidable for the selected private spokes.
    for removed,away in noncenter(0,0,()):
        ordinary=len(away)-len(rimset)
        counts=[0]*10
        available=all_extra^removed
        for j in bits(available):
            a,b=extra[j];counts[a]|=1<<b;counts[b]|=1<<a
        for q in range(32):
            selected=paid|(q<<5)
            necessary=sum(eix[e] for e in extra if not(incidence(e)&selected) and available&eix[e])
            need=ordinary+q.bit_count()+necessary.bit_count()-target
            verts=free|992
            if need>2*(verts.bit_count()//2):continue
            @lru_cache(None)
            def mate(V,goal):
                if goal<=0:return ()
                if 2*(V.bit_count()//2)<goal:return None
                v=V.bit_length()-1;rest=V^(1<<v)
                for w in bits(counts[v]&rest):
                    e=(w,v);saving=1+int(bool(necessary&eix[e]))
                    result=mate(rest^(1<<w),goal-saving)
                    if result is not None:return (e,)+result
                return mate(rest,goal)
            M=mate(verts,need)
            if M is None:continue
            taken=[tuple(sorted((*e,10))) for e in M]+list(away)
            x={extra[j] for j in bits(removed|necessary)}|set(M)|{(v+5,10) for v in bits(q)}
            assert len(x)-2*len(taken)<=target
            return tuple(taken),tuple(sorted(x))
    raise ValueError(('no matching',row,chosen,free,paid,target))

def produce(folder,dest):
    sites=json.loads((folder/'triangle_edge/survivors.json').read_text())
    basis=[tuple(map(int,ln.split())) for ln in (folder/'triangle_edge/triangle_edge-basis').read_text().splitlines()]
    traces=(folder/'mixed/triangle_edge.results').read_text().splitlines()
    tracesites=(folder/'mixed/triangle_edge.sites').read_text().splitlines()
    needed={i for i,pair in enumerate(sites) if any(has_another_tight_spoke(tuple(row)) for row in pair)}
    holes=[];success=[];hist={}
    for idx in sorted(needed):
        rows=sites[idx];raw=traces[idx].split()
        assert int(raw[0])==idx and list(map(int,tracesites[idx].split()))==[idx,*rows[0],*rows[1]]
        if raw[1]!='YES':
            assert raw[1]=='undecided';holes.append([idx,rows]);continue
        j,left,right,base,price0,price1=map(int,raw[2:])
        delta,x0,p0,b0,b1=basis[j];pcore=core_packing(p0)
        assert pcore is not None and delta==base==x0.bit_count()-2*len(pcore)
        P=list(pcore);X={CE[k] for k in bits(x0)}
        assert all(X.intersection(boundary(t)) for t in CT)
        for c,(flag,bdry,price) in enumerate(((left,b0,price0),(right,b1,price1))):
            R=tuple(rows[c]);free=bdry>>5;paid=(bdry&31)^31
            assert free==sum(1<<a for a in range(5) if not p0>>CE.index((c,a+2))&1)
            assert paid==sum(1<<a for a in range(5) if (c,a+2) in X)
            for h in bits(flag):
                e=tuple(a+2 for a in RIMS[h]);assert e in X and not p0>>CE.index(e)&1
            st,sx=local(R,flag,free,paid,price)
            def image(a):
                return a+2 if a<5 else 7+5*c+(a-5) if a<10 else c
            P.extend(tuple(sorted(map(image,t))) for t in st)
            X.update(tuple(sorted(map(image,e))) for e in sx)
        hist[len(X)-2*len(P)]=hist.get(len(X)-2*len(P),0)+1
        assert len(X)<=2*len(P)
        success.append([idx,rows,sorted(P),sorted(X)])
    (dest/'witnesses.jsonl').write_text(''.join(json.dumps(line,separators=(',',':'))+'\n' for line in success))
    (dest/'unresolved.json').write_text(json.dumps(holes,separators=(',',':'))+'\n')
    print('all adjacent',len(needed),'positive',len(success),'remaining',len(holes),'deficits',hist,'cache',local.cache_info(),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('folder',type=Path);p.add_argument('destination',type=Path)
 args=p.parse_args();produce(args.folder,args.destination)
