"""Assign demand copies to incident link triangles and check the four exact exceptional pairs."""
from collections import Counter
from functools import cache
from itertools import combinations
import argparse
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
FIVE=tuple(combinations(range(5),2))
RIM=tuple((u,v) for u in range(2,5) for v in (5,6))


def require(test,message):
    if not test:
        raise ValueError(message)


def boundary(S):
    return set(combinations(sorted(S),2))


@cache
def star(site,c):
    m,*parents=site
    E={(0,1)}|{(i,t) for i in (0,1) for t in range(2,7)}|set(RIM)
    off=7+5*c
    E.update((off+i,off+j) for k,(i,j) in enumerate(FIVE) if m>>k&1)
    E.update((t,off+i) for t,inc in enumerate(parents,2) for i in range(5) if inc>>i&1)
    E.update((c,p) for p in set(v for e in E for v in e if v>=off))
    return E


def neighbors(E,v):
    return {b if a==v else a for a,b in E if v in (a,b)}


@cache
def demand(site):
    E=star(site,0)
    vs=sorted(neighbors(E,0))
    triangles=[(u,v,w) for u,v,w in combinations(vs,3) if boundary((u,v,w))<=E]
    incident={v:tuple(j for j,t in enumerate(triangles) if v in t) for v in vs}
    require(len(incident[1])==6,'incorrect central rim')
    adj=sum(len(row)>=6 for v,row in incident.items() if v!=1)
    require(all(len(row)<=6 for row in incident.values()),'too many four-cliques')
    if adj or len(vs)!=11:
        return len(vs),adj,None
    jobs=[]
    for v,row in incident.items():
        jobs.extend([row]*(6 if v==1 else 2 if len(row)==5 else 0))
    assignment={}
    def augment(r,seen):
        for j in jobs[r]:
            if j in seen:continue
            seen.add(j)
            if j not in assignment or augment(assignment[j],seen):
                assignment[j]=r
                return True
        return False
    for r in range(len(jobs)):
        augment(r,set())
    return len(vs),0,len(jobs)-len(assignment)


def check_literal(pair,P,X):
    # Each side is a complete induced link. Verify their union preserves both.
    A,B=(star(tuple(r),c) for c,r in enumerate(pair))
    E=A|B
    for c,S in enumerate((A,B)):
        V=neighbors(S,c)|{c}
        require(neighbors(E,c)|{c}==V and E&boundary(V)==S&boundary(V),'central link changed')
    X0=set(map(tuple,X))
    require(len(X)==len(X0)<=2*len(P) and X0<=E and P,'cover budget')
    used=set()
    for t in P:
        q=boundary(t)
        require(len(t)==3 and len(q)==3 and q<=E and q.isdisjoint(used),'packing')
        used.update(q)
    marks=used-X0
    require(marks and all(a in (0,1) for a,b in marks),'uncontrolled mark')
    for a,b in marks:
        for w in neighbors(E,a)&neighbors(E,b):
            require(X0&boundary((a,b,w)),'uncovered marked triangle')
    return len(P),len(X0),len(marks)


def check(pairs,proofs=True):
    nfull=0;sites=set();hist=Counter();fail=[]
    earlier=None;deg=Counter()
    for i,pair in enumerate(pairs):
        pair=tuple(tuple(r) for r in pair)
        require(earlier is None or earlier<pair,'nonincreasing catalogue')
        earlier=pair
        info=[demand(s) for s in pair]
        if any(k for n,k,d in info):continue
        deg[tuple(sorted(n for n,k,d in info))]+=1
        if any(n!=11 for n,k,d in info):continue
        nfull+=1
        sites.update(pair)
        for c,(n,k,d) in enumerate(info):
            if d:fail.append([i,c,pair,d])
    for site in sites:hist[demand(site)[2]]+=1
    require(len(pairs)==100119 and nfull==98321 and len(sites)==10482,'wrong isolated degree-eleven domain')
    require(hist=={0:10479,3:3} and len(fail)==4,'unexpected Hall result')
    if proofs:
        records={r[0]:r for r in json.loads((HERE.parent/'certificates/tight-exclusions.json').read_text())}
        require(set(records)=={i for i,c,p,d in fail},'missing or extra certificate')
        for i,c,pair,d in fail:
            _,q,P,X=records[i]
            require(q==list(map(list,pair)),'different indexed pair')
            print(i,c,pair[c],d,check_literal(pair,P,X))
    print('isolated degree pairs',dict(sorted(deg.items())),'full rows',nfull,'sites/deficits',dict(hist))
    return fail


def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--survivors',type=Path,help='100119 sorted rows from the previous matching catalogue')
    g.add_argument('--tight-root',type=Path,help='rebuild the predecessor matching catalogue from repository sources')
    a=p.parse_args()
    if a.survivors:
        check(json.loads(a.survivors.read_text()))
    else:
        import sys
        from tempfile import TemporaryDirectory
        root=a.tight_root.resolve()
        sys.path.insert(0,str(root/'review'))
        sys.path.insert(0,str(root.parent/'missing-fork'))
        from catalogue import MISSING, check as upstream_check
        from replay import compare_sites
        with TemporaryDirectory(prefix='hall-census-') as name:
            folder=Path(name)
            _,_,exception=compare_sites('c++',folder,'k23',tuple(sorted(MISSING)),root/'certificates/core-templates.txt.gz')
            upstream_check(folder/'sites.txt',exception,None,inspect_survivors=check)
if __name__=='__main__':main()
