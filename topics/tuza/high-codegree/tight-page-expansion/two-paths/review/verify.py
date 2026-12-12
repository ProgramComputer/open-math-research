"""Independent two-route replay, using one sorted predecessor pair catalogue."""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import argparse
import gzip
import json
import subprocess
import tempfile

from geometry import bits,check_literal,decode_type,graph6,inside,observed,pair_graph,require

HERE=Path(__file__).resolve().parent

def data(p):
    return json.loads(p.read_text())


def checked_weights(a):
    profiles=data(a.signatures)
    keys={decode_type(s):i for i,s in enumerate(profiles)}
    require(len(keys)==len(profiles)==92,'duplicate or wrong number of keys')
    weights=[]
    for path,scale in ((a.routes,24),(a.saturated,5)):
        d=data(path)
        w=d['weights']
        require(d['scale']==scale and len(w)==len(keys) and max(w)==scale,'bad scale or length')
        require(all(type(v)==int and 0<=v<=scale for v in w),'bad potential')
        if scale==5:
            require(sum(v>0 for v in w)==14,'wrong support size')
            for i,(k,sides) in enumerate(profiles):
                if w[i]:
                    require(all(n==4-k for n,shape in sides),'positive unsaturated incidence')
        weights.append(w)
    return keys,weights


def hard_pairs(a):
    catalogue=data(a.survivors)
    require(len(catalogue)==100119,'wrong base size')
    domain=set()
    adjacent=0
    for i,rows in enumerate(catalogue):
        g=pair_graph(rows)
        if any(inside(g,g[c]&g[v])==6 for c in (0,1) for v in bits(g[c] & ~3)):
            adjacent+=1
            continue
        if g[0].bit_count()==g[1].bit_count()==11:
            domain.add(i)
    require(adjacent==712 and len(domain)==98321,'matching or degree filter mismatch')
    def take(record):
        i,rows,pk,x=record
        require(i in domain and rows==catalogue[i],'literal key mismatch or duplicate')
        check_literal(pair_graph(rows),pk,x)
        domain.remove(i)
    exceptions=data(a.four)
    require(len(exceptions)==4,'missing old Hall exceptions')
    for ex in exceptions:
        take(ex)
    count=0
    with gzip.open(a.literals,'rt') as f:
        for line in f:
            take(json.loads(line))
            count+=1
    require(count==82232 and len(domain)==16085,'incomplete remaining domain')
    print('100119 input pairs, 712 matching exclusions, 98321 isolated full-degree pairs; 4 + 82232 literal reductions, 16085 remaining',flush=True)
    return [(i,pair_graph(catalogue[i])) for i in sorted(domain)]


def matched(a,keys,weights):
    hard=hard_pairs(a)
    allowed=set()
    demand={}
    for i,g in hard:
        types=[keys[observed(g,g[z],0,1)] for z in range(2,7)]
        allowed.update(types)
        demand[i]=types
    require(len(allowed)==71,'hard signature support differs')
    hist=[Counter(),Counter()]
    for i,g in hard:
        candidates=[]
        # A prospective tight edge seen at an endpoint cannot meet either
        # center, nor join two common pages (one tight edge per K4).
        for c in (0,1):
            for x,y in combinations(bits(g[c] & ~3),2):
                if x<7 and y<7 or not g[x] & (1<<y):
                    continue
                s=keys.get(observed(g,g[c],x,y))
                if s in allowed:
                    candidates.append((x,y,s))
        for k,w in enumerate(weights):
            # Enumerate disjoint edges by including or dropping candidates.
            items=[((1<<x)|(1<<y),w[s]) for x,y,s in candidates if w[s]]
            @cache
            def max_weight(j,occupied):
                if j==len(items):
                    return 0
                mask,price=items[j]
                best=max_weight(j+1,occupied)
                if not mask&occupied:
                    best=max(best,price+max_weight(j+1,occupied|mask))
                return best
            margin=sum(w[s] for s in demand[i])-max_weight(0,0)
            hist[k][margin]+=1
            max_weight.cache_clear()
    for h,m in zip(hist,(48,6)):
        print('matched minimum',min(h),'on',h[min(h)],'pairs',flush=True)
        require(min(h)>=m,'matched surplus gap')
    return allowed


def unmatched(lines,keys,allowed,weights):
    counts=Counter()
    multisets={False:set(),True:set()}
    maxval={False:0,True:0}
    for line in lines:
        filtered,code=line.split()
        reduced=bool(int(filtered))
        g=graph6(code)
        full=(1<<len(g))-1
        choices=[[] for _ in g]
        for x,ns in enumerate(g):
            for y in bits(ns & (~0<<(x+1))):
                s=keys.get(observed(g,full,x,y))
                if s in allowed:
                    choices[x].append((y,s))
        any_mark=False
        def walk(free,ids):
            if len(ids)==5:
                yield tuple(sorted(ids))
                return
            if free.bit_count()<2*(5-len(ids)):
                return
            bit=free & -free
            x=bit.bit_length()-1
            for y,s in choices[x]:
                if free & (1<<y):
                    yield from walk(free^bit^(1<<y),ids+[s])
            yield from walk(free^bit,ids)
        for m in walk(full,[]):
            any_mark=True
            counts[reduced,'markings']+=1
            multisets[reduced].add(m)
            maxval[reduced]=max(maxval[reduced],sum(weights[i] for i in m))
        if any_mark:
            counts[reduced,'graphs']+=1
    return counts,multisets,maxval


def observer_census(a,keys,allowed,weights):
    counts=Counter()
    multisets={False:set(),True:set()}
    extremes={False:0,True:0}
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'filter'
        subprocess.run([a.cxx,'-O3','-std=c++20',str(HERE/'census.cpp'),'-o',str(exe)],check=True)
        for n in (10,11):
            with subprocess.Popen([a.geng,'-q','-d2','-D5',str(n)],stdout=subprocess.PIPE) as generator:
                try:
                    batch=subprocess.run([exe,str(n)],stdin=generator.stdout,capture_output=True,text=True,check=True)
                finally:
                    generator.stdout.close()
                require(generator.wait()==0,'geng failed')
            target={10:(10,754464,701099,580,175,405),11:(11,14667433,14023977,30678,3723,26955)}
            require(tuple(map(int,batch.stderr.split()[::2]))==target[n],'unexpected graph counts')
            print(batch.stderr.strip(),flush=True)
            count,types,maximum=unmatched(batch.stdout.splitlines(),keys,allowed,weights)
            counts+=count
            for r in (False,True):
                multisets[r]|=types[r]
                extremes[r]=max(extremes[r],maximum[r])
    raw=multisets[True]|multisets[False]
    print('before cone reductions:',sum(counts[r,'graphs'] for r in (False,True)),'graphs,',
          sum(counts[r,'markings'] for r in (False,True)),'markings,',len(raw),'multisets, max',max(extremes.values()),flush=True)
    print('after cone reductions:',counts[False,'graphs'],'graphs,',counts[False,'markings'],'markings,',
          len(multisets[False]),'multisets, max',extremes[False],flush=True)
    require(sum(counts[r,'graphs'] for r in (False,True))==6024 and
            sum(counts[r,'markings'] for r in (False,True))==9800 and
            len(raw)==4882 and max(extremes.values())==96,'raw five-mark domain differs')
    require(counts[False,'graphs']==5642 and counts[False,'markings']==9406 and len(multisets[False])==4751 and extremes[False]<=96,'unmatched cap fails')
    if a.comparison:
        require(multisets[False]==set(map(tuple,data(a.comparison))),'original multiset list differs')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('signatures','routes','saturated','survivors','literals','four'):
        p.add_argument('--'+key,required=True,type=Path)
    p.add_argument('--comparison',type=Path)
    p.add_argument('--geng',default='geng')
    p.add_argument('--cxx',default='c++')
    a=p.parse_args()
    keys,weights=checked_weights(a)
    allowed=matched(a,keys,weights)
    observer_census(a,keys,allowed,weights[0])


if __name__=='__main__':
    main()
