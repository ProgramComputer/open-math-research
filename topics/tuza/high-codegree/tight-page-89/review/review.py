"""Check the signature-89 domain, old packings and covers, and complete every third-center chamber."""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import argparse,gzip,json,sys

HERE=Path(__file__).resolve().parent
FIVE=tuple(combinations(range(5),2))


def require(t,msg):
    if not t:raise ValueError(msg)


def indices(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b


def put(G,u,v):
    G[u]|=1<<v;G[v]|=1<<u


def internal(G,C):
    return sum((G[u]&C).bit_count() for u in indices(C))//2


@cache
def star(site,c):
    g=[0]*17
    put(g,0,1)
    for a in range(2,7):
        put(g,0,a);put(g,1,a)
    for a in (2,3,4):
        for b in (5,6):put(g,a,b)
    off=7+5*c
    for j,(a,b) in enumerate(FIVE):
        if site[0]>>j&1:put(g,off+a,off+b)
    for q,m in enumerate(site[1:],2):
        for a in indices(m):put(g,q,off+a)
    for v in range(off,off+5):
        if g[v]:put(g,c,v)
    counts=[internal(g,g[v]&g[c]) for v in indices(g[c])]
    require(counts.count(6)>=1 and max(counts)==6,'invalid site geometry')
    return tuple(g),len(counts),counts.count(6)-1


def graph(pair):
    a,b=(star(tuple(s),c)[0] for c,s in enumerate(pair))
    return [x|y for x,y in zip(a,b)]


def is_89(g,p):
    Q=g[0]&g[1]&g[p]
    if Q.bit_count()!=3 or internal(g,Q):return False
    x=g[0]&g[p]&~(Q|2)
    y=g[1]&g[p]&~(Q|1)
    if (x.bit_count(),y.bit_count())!=(1,1):return False
    u=x.bit_length()-1;v=y.bit_length()-1
    a=g[u]&Q;b=g[v]&Q
    return sorted((a.bit_count(),b.bit_count()))==[1,2] and not a&b


def scope(pairs):
    out={};counts=Counter();adj=0;full=0
    for i,p in enumerate(pairs):
        info=[star(tuple(s),c)[1:] for c,s in enumerate(p)]
        if any(d!=11 for d,extra in info):continue
        g=graph(p)
        # Directly examine the induced two partial endpoint stars at all five observers.
        tips=tuple(v for v in indices(g[0]&g[1]) if is_89(g,v))
        if not tips:continue
        full+=1
        if any(extra for d,extra in info):adj+=1;continue
        out[i]=tips;counts[len(tips)]+=1
    require(len(pairs)==100119 and full==4176 and adj==6 and len(out)==4170,'wrong domain')
    print('raw catalogue',len(pairs),'full-degree family',full,'adjacent tight',adj,
          'isolated family',len(out),'eligible pivots',dict(counts),flush=True)
    return out

def boundary(t):
    return set(combinations(sorted(t),2))


def check(g,P,X,centers,pivot=None,anchors=()):
    edges={(v,u) for v,bits in enumerate(g) for u in indices(bits) if v<u}
    X2=set(map(tuple,X))
    require(X2<=edges and len(X2)==len(X) and P,'empty packing or bad selected edges')
    used=set()
    for t in P:
        q=boundary(t)
        require(len(t)==len(set(t))==len(q)==3 and q<=edges and not used&q,'invalid literal packing')
        used.update(q)
    marks=used-X2
    require(all(set(e)&centers for e in marks),'mark outside inspected centers')
    for a,b in marks:
        for v in indices(g[a]&g[b]):
            require(X2&boundary((a,b,v)),'marked old triangle uncovered')
    if pivot is None:
        require(len(X2)<=2*len(P) and marks,'two-center budget')
        return
    # Newly matched z-spokes can mark an old triangle, even if this packing
    # did not use an edge of that triangle. Test them all on the old pivot star.
    for a,b in combinations(indices(g[pivot]),2):
        if g[a]>>b&1:require(X2&boundary((pivot,a,b)),'old pivot triangle newly exposed')
    spokes=[tuple(sorted((pivot,a))) for a in anchors]
    return (sum(1<<i for i,e in enumerate(spokes) if e in used),
            sum(1<<i for i,e in enumerate(spokes) if e in X2),len(X2)-2*len(P))


def review(pairs,args):
    selected=scope(pairs)
    checked=set()
    with gzip.open(args.data/'two-centers.jsonl.gz','rt') as f:
        literal_rows=[json.loads(line) for line in f]
    for i,sites,P,X in literal_rows:
        require(i not in checked and i in selected and sites==list(map(list,pairs[i])),'wrong two-center row')
        check(graph(sites),P,X,{0,1})
        checked.add(i)
    hard=sorted(set(selected)-checked)
    require(len(checked)==4142 and len(hard)==28 and all(len(selected[i])==1 for i in hard),'wrong residual')
    print('independently verified two-star literals',len(checked),'remaining pairs',len(hard),flush=True)
    chambers={}
    with gzip.open(args.data/'three-centers.jsonl.gz','rt') as f:
        for line in f:
            i,sites,z,r,records=json.loads(line)
            require(i in hard and sites==list(map(list,pairs[i])) and z in selected[i] and r in (0,1),
                    'wrong three-center record')
            require((i,r) not in chambers,'duplicate three-center record')
            chambers[i,r]=records
    work=[];missing=[];ncert=0;old_book=0
    for i in hard:
        p=selected[i][0];base=graph(pairs[i])
        A=tuple(indices(base[p]&~3))
        parents=tuple(v for v in A if v>=7)
        require(len(A)==5 and len(parents)==2 and parents[0]<12<=parents[1],'wrong separation')
        for r in (0,1):
            g=base.copy()
            if r:put(g,*parents)
            book=max((g[a]&g[b]).bit_count() for a,B in enumerate(g) for b in indices(B))
            if book>5:old_book+=1;continue
            if (i,r) not in chambers:
                missing.append((i,r));continue
            qs=chambers[i,r];rows=[]
            require(qs,'empty chamber')
            for rec in qs:
                sig=check(g,rec['P'],rec['X'],{0,1,p},p,A)
                require(list(sig)==rec['signature'],'literal boundary mismatch')
                rows.extend(sig)
            ncert+=len(qs)
            work.append(' '.join(map(str,[i,p,r,*g,*A,len(qs),*rows])))
    print('available chambers',len(work),'old-book',old_book,'templates',ncert,'missing',missing,flush=True)
    with TemporaryDirectory() as name:
        binary=Path(name)/'extend'
        run([args.cxx,'-std=c++20','-O3',HERE/'extend.cpp','-o',binary],check=True)
        result=run([binary],input='\n'.join(work)+'\n',text=True,check=True,stdout=-1)
        print(result.stdout,end='',flush=True)
    failures=[]; keys=set(); totals=Counter()
    for row in result.stdout.splitlines():
        i,r,total,passed,book,gaps,example=map(int,row.split())
        require((i,r) in chambers and (i,r) not in keys,'mismatched chamber output')
        keys.add((i,r))
        totals.update(encodings=total,positive=passed,book=book,gaps=gaps)
        if gaps:failures.append((i,r,gaps,example))
        require(total==passed+book+gaps,'partition discrepancy')
    require(len(work)==56 and set(chambers)==keys and not missing and not failures,'uncovered chambers')
    require(totals=={'encodings':13670020,'positive':13670008,'book':12,'gaps':0},'unexpected completion totals')
    print('full coverage',dict(totals),flush=True)
    print('uncovered in available chambers',failures,flush=True)


def main():
    a=argparse.ArgumentParser(description=__doc__)
    group=a.add_mutually_exclusive_group(required=True)
    group.add_argument('--survivors',type=Path);group.add_argument('--tight-root',type=Path)
    a.add_argument('data',type=Path,help='directory containing the two final gzip certificate archives')
    a.add_argument('--cxx',default='c++')
    args=a.parse_args()
    if args.survivors:review(json.loads(args.survivors.read_text()),args)
    else:
        root=args.tight_root.resolve()
        sys.path.insert(0,str(root/'review'));sys.path.insert(0,str(root.parent/'missing-fork'))
        from catalogue import MISSING,check as domain
        from replay import compare_sites
        with TemporaryDirectory() as tmp:
            t=Path(tmp);_,_,exc=compare_sites(args.cxx,t,'k23',sorted(MISSING),root/'certificates/core-templates.txt.gz')
            domain(t/'sites.txt',exc,None,inspect_survivors=lambda ps:review(ps,args))
if __name__=='__main__':main()
