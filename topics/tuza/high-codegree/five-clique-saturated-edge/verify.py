"""Recheck the five-clique saturation conclusion starting from clique contacts and graph links."""
from collections import Counter,defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,json,os,subprocess
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
here=Path(__file__).resolve().parent
pairs=list(combinations(range(5),2))
triples=list(combinations(range(5),3))

def code(contacts):
    return min(tuple(sorted(tuple(sorted(p[v] for v in c)) for c in contacts))
               for p in permutations(range(5)))

def range_check(cases):
    data=(here.parent/'five-clique-pages/classes.jsonl.gz')
    counts=Counter()
    original=set()
    for line in gzip.decompress(data.read_bytes()).splitlines():
        tr,ps,_,wit=json.loads(line)
        cs=[e for e,n in zip(pairs,ps) for _ in range(n)]+[t for i,t in enumerate(triples) if tr>>i&1]
        uses=Counter(e for s in cs for e in combinations(s,2))
        if max(uses.values(),default=0)>1:continue
        counts[wit is None]+=1
        if wit is None:original.add(code(cs))
    assert counts=={True:5,False:61} and len(cases)==5
    assert original=={code(c['contacts']) for c in cases}
    print('66 classes with at most one exterior page per edge. The five residual classes match the displayed inputs.')

def boundary(c):
    cs=[tuple(t) for t in c['contacts']]
    groups=[[j for j,t in sorted(enumerate(cs),key=lambda x:(-len(x[1]),x[0])) if i in t] for i in range(5)]
    types=[2 if any(len(cs[j])==3 for j in group) else len(group) for group in groups]
    core=set(pairs)|{(v,5+j) for j,t in enumerate(cs) for v in t}
    coretris=triples+[(*e,5+j) for j,t in enumerate(cs) for e in combinations(t,2)]
    rules=[]
    for packing,X in c['templates']:
        bought=set(map(tuple,X));assert len(bought)==len(X) and bought<=core
        spent=set()
        for t in packing:
            assert tuple(t) in coretris
            e=set(combinations(t,2));assert not e&spent;spent|=e
        assert packing and all(bought & set(combinations(t,2)) for t in coretris)
        row=[]
        for v,group in enumerate(groups):
            occ=sum(1<<i for i,j in enumerate(group) if (v,5+j) in spent)
            paid=sum(1<<i for i,j in enumerate(group) if (v,5+j) in bought)
            row.append(16*occ+paid)
        rules.append((len(X)-2*len(packing),row))
    return types,rules

def arrangements(kind):
    if kind==2:return [(0,*p) for p in permutations([1,2])]
    return permutations(range(kind))

def relabel(state,p):
    def conv(x):return sum(1<<p[i] for i in range(len(p)) if x>>i&1)
    return 16*conv(state//16)+conv(state%16)

def estimates(prices,kind,rules,v):
    rows=set()
    for cost in prices.values():
        for p in arrangements(kind):rows.add(tuple(cost[relabel(s[v],p)] for d,s in rules))
    maxima=[]
    for r in sorted(rows,reverse=True):
        if not any(all(x<=y for x,y in zip(r,m)) for m in maxima):maxima.append(r)
    return maxima

def verify():
    cases=json.loads((here/'templates.json').read_text());range_check(cases)
    systems=[boundary(c) for c in cases]
    needed=defaultdict(set)
    for types,rules in systems:
        for v,kind in enumerate(types):
            needed[kind].update(relabel(s[v],p) for d,s in rules for p in arrangements(kind))
    costs={}
    with TemporaryDirectory() as temp:
        out=Path(temp)
        for fn in ['sites','wing']:
            subprocess.run([os.environ.get('CXX','c++'),'-std=c++20','-O3',here/(fn+'.cpp'),'-o',out/fn],check=True)
        for kind,states in sorted(needed.items()):
            states=sorted(states)
            if kind==2:
                # At a center meeting the triple contact, buy the remaining
                # occupied spokes and leave the wing packing empty.
                costs[kind]={0:{s:((s//16)&~(s%16)).bit_count() for s in states}}
                continue
            roots=subprocess.check_output([out/'sites',str(kind)])
            lines=subprocess.check_output([out/'wing',*map(str,states)],input=roots).splitlines()
            table={}
            for line in lines:
                m,*prices=map(int,line.split());assert len(prices)==len(states) and m not in table
                table[m]=dict(zip(states,prices))
            assert len(table)=={3:168,4:449}[kind]
            costs[kind]=table
        for j,(types,rules) in enumerate(systems):
            factors=[estimates(costs[t],t,rules,v) for v,t in enumerate(types)]
            checked=0
            for tup in product(*factors):
                assert any(d+sum(a[i] for a in tup)<=0 for i,(d,s) in enumerate(rules))
                checked+=1
            print('Case',j+1,'templates',len(rules),'factor sizes',[len(a) for a in factors],'covered',checked,flush=True)
if __name__=='__main__':
    verify()
