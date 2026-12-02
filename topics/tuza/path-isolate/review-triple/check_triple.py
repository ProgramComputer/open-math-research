#!/usr/bin/env python3
"""Independent matching-first reconstruction of three-center certificates.

No imports from the supplied side optimizer or pruning computation. Checks all
16^3 labelled combinations, including mixed spike-edge flags, when possible.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path
import time

HERE=Path(__file__).resolve().parent
TYPES=('J?`adgymC[?','J?b@bTYlDg?','JCOf?zofBW?','JCOfBfKNCw?')
CENTERS=frozenset(range(3))
SPIKE={(0,1):5,(0,2):6,(1,2):7}
def edge(a,b):return tuple(sorted((a,b)))
def need(ok,why):
    if not ok:raise ValueError(why)

def read_graph6(record):
    chars=[ord(c)-63 for c in record];n=chars[0]
    need(0<=n<=62 and len(chars)==1+(n*(n-1)//2+5)//6,'bad graph6')
    adj=[set() for _ in range(n)];position=0
    for b in range(n):
        for a in range(b):
            if chars[1+position//6]>>(5-position%6)&1:adj[a].add(b);adj[b].add(a)
            position+=1
    return adj

def matchings(n,ee):
    adj=[set() for _ in range(n)]
    for a,b in ee:adj[a].add(b);adj[b].add(a)
    def walk(available):
        if not available:yield ();return
        a=min(available);other=available-{a}
        for b in sorted(adj[a]&other):
            for mm in walk(other-{b}):yield ((a,b),)+mm
        yield from walk(other)
    return walk(frozenset(range(n)))

def vertex_cover(ee,private):
    ee=tuple(sorted(ee));incident={a:sum(1<<i for i,e in enumerate(ee) if a in e) for a in private}
    @lru_cache(None)
    def solve(mask):
        if not mask:return ()
        i=(mask&-mask).bit_length()-1;answer=None
        for a in ee[i]:
            if a not in private:continue
            qq=solve(mask&~incident[a])
            if qq is not None and (answer is None or len(qq)+1<len(answer)):answer=(a,)+qq
        return answer
    return ee,solve

class Side:
    def __init__(self,n,ee):
        self.n=n;self.ee=frozenset(ee);self.queries={};self.remainders=[]
        states={frozenset():()}
        for t in combinations(range(n+4),3):
            te=frozenset(combinations(t,2))
            if not te<=self.ee:continue
            for used,packing in tuple(states.items()):
                if not used&te:states[used|te]=packing+(t,)
        for removed,packing in states.items():
            ee,cover=vertex_cover(self.ee-removed,set(range(n)));idx={e:i for i,e in enumerate(ee)}
            mm=[]
            for matching in matchings(n+4,ee):
                tipmask=sum(1<<j for j in range(4) if any(n+j in e for e in matching))
                mm.append((matching,tipmask,sum(1<<idx[e] for e in matching)))
            self.remainders.append((packing,ee,cover,mm))
    def best(self,spent,selected):
        key=spent,selected
        if key in self.queries:return self.queries[key]
        answer=None
        for packing,ee,cover,mm in self.remainders:
            full=(1<<len(ee))-1
            covered=sum(1<<i for i,e in enumerate(ee)
                        if any(selected>>j&1 and self.n+j in e for j in range(4)))
            for matching,tipmask,removed in mm:
                if spent&tipmask:continue
                qq=cover(full&~covered&~removed)
                if qq is None:continue
                cost=len(packing)+len(qq)-len(matching)
                if answer is None or cost<answer['cost']:
                    answer={'cost':cost,'packing':packing,'matching':matching,'Q':qq}
        need(answer is not None,'no side certificate')
        self.queries[key]=answer;return answer

def options():
    result=[];geometry=[]
    for record in TYPES:
        adj=read_graph6(record);roots=[]
        for r,nn in enumerate(adj):
            if len(nn)!=4:continue
            degrees=sorted(len(adj[a]&nn) for a in nn)
            if degrees==[0,1,1,2]:roots.append(r)
        need(len(adj)==11 and len(roots)==2,'unexpected surviving-link roots')
        aa,bb=roots;need(bb in adj[aa],'roots not adjacent')
        for r,q in permutations(roots):
            need({x for x in adj[r] if len(adj[x]&adj[r])==2}=={q},'roots not reciprocal path middles')
            leaves=adj[r]&adj[q];need(len(leaves)==2,'not two universal leaves')
            for ordered in permutations(sorted(leaves)):
                extra_r=adj[r]-{q,*leaves};extra_q=adj[q]-{r,*leaves}
                need(len(extra_r)==len(extra_q)==1,'not two pair spikes')
                z,y=next(iter(extra_r)),next(iter(extra_q));tips=[*ordered,z,y]
                fixed=[r,q,*tips];private=sorted(set(range(11))-set(fixed));n=len(private)
                fixed_edges={edge(i,j) for i,j in combinations(range(6),2) if fixed[j] in adj[fixed[i]]}
                expected={(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5)}
                flag=int(y in adj[z]);need(fixed_edges==expected|({(4,5)} if flag else set()),'wrong fixed geometry')
                raw={v:i for i,v in enumerate(private)}|{v:n+i for i,v in enumerate(tips)}
                ee={edge(raw[a],raw[b]) for a,b in combinations(raw,2)
                    if b in adj[a] and (a in private or b in private)}
                result.append({'graph6':record,'roots':[r,q],'leaves':list(ordered),'flag':flag,
                               'private':private,'tips':tips,'n':n,'side_edges':sorted(ee)})
        geometry.append({'graph6':record,'roots':roots,'flag':result[-1]['flag']})
    need(len(result)==16,'wrong labelled option count')
    return result,geometry

def core_graph(flags):
    ee=set(combinations(range(3),2))|{edge(c,l) for c in range(3) for l in (3,4)}
    ee|={edge(c,s) for pair,s in SPIKE.items() for c in pair}
    tips=[]
    for c in range(3):
        other=[v for v in range(3) if v!=c]
        tt=[3,4,SPIKE[edge(c,other[0])],SPIKE[edge(c,other[1])]];tips.append(tt)
        if flags[c]:ee.add(edge(tt[2],tt[3]))
    return ee,tips

def core_state(ee,template,tips):
    packing=[tuple(t) for t in template[0]];cover={tuple(e) for e in template[1]}&ee;spent=set()
    for t in packing:
        te=set(combinations(sorted(t),2))
        if not te<=ee or te&spent:return None
        spent|=te
    if any(not (set(e)&CENTERS) and e not in cover for e in spent):return None
    if any(not(set(combinations(t,2))&cover) for t in combinations(range(8),3)
           if CENTERS&set(t) and set(combinations(t,2))<=ee):return None
    ss=[sum(1<<j for j,v in enumerate(tt) if edge(c,v) in spent) for c,tt in enumerate(tips)]
    cc=[sum(1<<j for j,v in enumerate(tt) if edge(c,v) in cover) for c,tt in enumerate(tips)]
    return packing,cover,ss,cc,len(cover)-2*len(packing)

def check_certificate(ee,packing,cover):
    need(len(cover)==len(set(cover)),'duplicate cover edges');cover=set(cover)
    need(cover<=ee and len(cover)<=2*len(packing),'bad cover or positive deficit');used=set()
    for t in packing:
        need(len(t)==len(set(t))==3,'bad packed triple');te=set(combinations(sorted(t),2))
        need(te<=ee and not te&used,'invalid or overlapping packed triangles');used|=te
    need(all(set(e)&CENTERS or e in cover for e in used),'spent edge outside centers not selected')
    adj=[set() for _ in range(max(v for e in ee for v in e)+1)]
    for a,b in ee:adj[a].add(b);adj[b].add(a)
    for c in CENTERS:
        need(len(adj[c])==11,'center neighborhood not fully reconstructed')
        for a,b in combinations(sorted(adj[c]),2):
            if edge(a,b) in ee:need(bool({edge(c,a),edge(c,b),edge(a,b)}&cover),'uncovered center triangle')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--report',type=Path);args=ap.parse_args();start=time.monotonic()
    rows,geometry=options();cache={};oracles=[]
    for row in rows:
        key=row['n'],tuple(map(tuple,row['side_edges']))
        if key not in cache:cache[key]=Side(row['n'],row['side_edges'])
        oracles.append(cache[key])
    source=json.loads((HERE/'core-templates.json').read_text());templates=[choice for family in source for choice in family['choices']]
    states={}
    for flags in product(range(2),repeat=3):
        ee,tips=core_graph(flags);states[flags]=(ee,tips,[(j,ss) for j,t in enumerate(templates) if (ss:=core_state(ee,t,tips)) is not None])
    profiles=[tuple(o.best(s,c)['cost'] for s in range(16) for c in range(16)) for o in oracles]
    distinct_profiles={str(flag):len({p for row,p in zip(rows,profiles) if row['flag']==flag}) for flag in range(2)}
    counters=Counter();failed=[];rules=[];costs=Counter();upper_edges=Counter()
    for triple in product(range(len(rows)),repeat=3):
        flags=tuple(rows[i]['flag'] for i in triple);core,tips,choices=states[flags];selected=None
        for tid,(packing,cover,spent,purchased,cost) in choices:
            side=[oracles[i].best(s,c) for i,s,c in zip(triple,spent,purchased)]
            if cost+sum(v['cost'] for v in side)<=0:selected=(tid,packing,cover,side);break
        if selected is None:failed.append({'options':triple,'flags':flags});continue
        tid,packing,cover,side=selected;packing=list(packing);cover=list(cover);ee=set(core);start_vertex=8
        for c,i,ww in zip(range(3),triple,side):
            row=rows[i];n=row['n'];rename={**{v:start_vertex+v for v in range(n)},**{n+j:v for j,v in enumerate(tips[c])}}
            ee|={edge(c,start_vertex+v) for v in range(n)}|{edge(rename[a],rename[b]) for a,b in row['side_edges']}
            for t in ww['packing']:
                tt=tuple(rename[v] for v in t);packing.append(tt);cover.extend(combinations(sorted(tt),2))
            packing.extend((c,rename[a],rename[b]) for a,b in ww['matching'])
            cover.extend(edge(rename[a],rename[b]) for a,b in ww['matching'])
            cover.extend(edge(c,rename[v]) for v in ww['Q']);start_vertex+=n
        check_certificate(ee,packing,cover)
        # Add every extra edge invisible in all three complete center links.
        memberships={v:{c for c in CENTERS if edge(c,v) in ee} for v in range(3,start_vertex)}
        extra={edge(a,b) for a,b in combinations(range(3,start_vertex),2)
               if edge(a,b) not in ee and not memberships[a]&memberships[b]}
        check_certificate(ee|extra,packing,cover)
        key=''.join(map(str,flags));counters[key]+=1;costs[len(cover)-2*len(packing)]+=1;upper_edges[len(extra)]+=1
        rules.append({'options':triple,'flags':flags,'template':tid,'packing':packing,'cover':cover,
                      'extra_edges_checked':len(extra)})
    report={'date':'2026-12-02','scope':'three-center composition conditional on the four surviving link types; pruning is a separate review',
            'geometry':geometry,'labelled_side_options':len(rows),'distinct_labelled_side_graphs':len(cache),
            'distinct_side_profiles_by_flag':distinct_profiles,
            'labelled_triples_tested':len(rows)**3,'successful_triples':len(rules),
            'claimed_flag_triples_tested':sum(v for k,v in counters.items() if k in ('000','111')),
            'claimed_flag_failures':[r for r in failed if r['flags'] in [(0,0,0),(1,1,1)]],
            'exploratory_mixed_template_failures':len(failed),
            'exploratory_mixed_failures_by_flags':dict(Counter(''.join(map(str,r['flags'])) for r in failed)),
            'exploratory_mixed_failure_examples':failed[:4],
            'success_by_flags':dict(sorted(counters.items())),'deficit_histogram':dict(sorted(costs.items())),
            'all_invisible_extra_edges_checked':True,'extra_edge_count_histogram':dict(sorted(upper_edges.items())),
            'side_packing_counts':sorted({len(o.remainders) for o in cache.values()}),
            'queried_boundary_states':sum(len(o.queries) for o in cache.values()),
            'formal_verification':'None: no Lean or Rocq proof checked','elapsed_seconds':round(time.monotonic()-start,3),
            'sha256':{name:sha256((HERE/name).read_bytes()).hexdigest() for name in ('check_triple.py','core-templates.json')}}
    if args.report:args.report.write_text(json.dumps(report,indent=2)+'\n')
    (HERE/'reconstructed-certificates.json').write_text(json.dumps({'side_options':rows,'certificates':rules},separators=(',',':'))+'\n')
    print(json.dumps(report,indent=2))
    need(not [r for r in failed if r['flags'] in [(0,0,0),(1,1,1)]],'a claimed supported flag class failed')

if __name__=='__main__':main()
