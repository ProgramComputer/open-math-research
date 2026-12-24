"""Finite checks for the exchange criterion, Python 3.10+, no packages."""
from functools import cache
from itertools import combinations

def bits(s):
    while s:
        e=s & -s
        yield e
        s^=e

def subsets(s):
    x=s
    while x:
        yield x
        x=(x-1)&s
    yield 0

def clutter(n,pred):
    return tuple(x for x in range(1,1<<n) if pred(x) and not any(pred(x^e) for e in bits(x)))

def legal(cl,x):
    return all(c&x!=c for c in cl)

def sequence(cl,n):
    # Last set in sequence has a fresh element e which earlier sets avoided.
    d=[0]*(1<<n)
    for c in cl:
        for e in bits(c):
            d[c]|=e
    for i in range(n):
        e=1<<i
        for x in range(1<<n):
            if e&x: d[x]|=d[x^e]
    for x,out in enumerate(d):
        d[x]=max((d[x^e]+1 for e in bits(out)),default=0)
    return d

def sequence_slow(cl,x,used=0):
    return max((1+sequence_slow(cl,x,used|c) for c in cl if c&x==c and c&~used),default=0)

def check_partition(n=4):
    full=(1<<n)-1
    cls=[]
    def extend(t,first):
        cls.append(t)
        for c in range(first,full+1):
            if legal(t,c):
                extend(t+(c,),c+1)
    extend((),1)
    vals=[]
    for cl in cls:
        d=sequence(cl,n)
        assert d==[sequence_slow(cl,x) for x in range(full+1)]
        feasible=sum(1<<x for x in range(full+1) if legal(cl,x))
        reverse=sum(1<<(full^x) for x in range(full+1) if legal(cl,x))
        vals.append((d,feasible,reverse))
    passes=fails=unknown=minimal=0
    for d,f,_ in vals:
        for e,_,g in vals:
            can=bool(f&g)
            if all(d[x]+e[x]<=x.bit_count() for x in range(full+1)):
                assert can
                passes+=1
            elif not can:
                fails+=1
                feasible={0:True}
                for D in range(1,full+1):
                    feasible[D]=any((f>>x)&(g>>(full^(D^x)))&1 for x in subsets(D))
                    if not feasible[D] and all(feasible[D^i] for i in bits(D)):
                        minimal+=1
                        assert d[D]+e[D]>D.bit_count()
                assert not feasible[full]
            else:
                unknown+=1
    print('clutters',len(cls),'ordered pairs',len(cls)**2,'certified',passes,'infeasible',fails,'unresolved feasible',unknown,'minimal subsets',minimal)

def supermod(f):
    n=len(f)
    return all(f[x]+f[x^i^j]>=f[x^i]+f[x^j] for x in range(n) for i,j in combinations(bits(n-1-x),2))

def scan(n=5):
    edges=list(combinations(range(n+1),2))
    def edge(e):
        return 1<<edges.index(tuple(sorted(e)))
    rim=[e for e in edges if n not in e]
    tlist=tuple(sum(edge(e) for e in combinations(v,2)) for v in combinations(range(n+1),3))
    @cache
    def opt(G):
        t=next((t for t in tlist if t&G==t),None)
        if t is None:
            return 0,0
        hit=min(opt(G^e)[0] for e in bits(t))+1
        # Either avoid the prescribed edge, or use a triangle through it.
        f=next(bits(t))
        pack=max(opt(G^f)[1],max(1+opt(G^z)[1] for z in tlist if z&f and z&G==z))
        return hit,pack
    totals=[0]*7
    first=None
    fullrim=sum(edge(e) for e in rim)
    for H in subsets(fullrim):
        tau,nu=opt(H)
        s=2*nu-tau
        assert s>=0
        for stars in range(1<<n):
            G=H|sum(edge((i,n)) for i in range(n) if stars>>i&1)
            L=[e for e in rim if edge(e)&H and all(stars>>i&1 for i in e)]
            m=len(L)
            if not m:
                continue
            full=(1<<m)-1
            sizes=[x.bit_count() for x in range(full+1)]
            x_to_E=[sum(edge(e) for i,e in enumerate(L) if x>>i&1) for x in range(full+1)]
            is_m=[len({v for i,e in enumerate(L) if x>>i&1 for v in e})==2*sizes[x] for x in range(full+1)]
            a=[tau-opt(H^z)[0] for z in x_to_E]
            b=[nu-opt(H^z)[1] for z in x_to_E]
            h=[sizes[x]-a[x] for x in range(full+1)]
            isconvex=supermod(h) and supermod(b)
            for t in range(s//2+1):
                totals[0]+=1
                pc=clutter(m,lambda x:is_m[x] and b[x]>t)
                cc=clutter(m,lambda x:h[x]>s-2*t)
                if not (pc and cc):
                    totals[1]+=1
                    continue
                totals[2]+=1
                d,e=sequence(pc,m),sequence(cc,m)
                ok=all(d[x]+e[x]<=sizes[x] for x in range(full+1))
                if isconvex:
                    assert ok
                if ok:
                    totals[3]+=1
                    y=next(y for y in range(full+1) if legal(cc,y) and legal(pc,full^y))
                    assert h[y]<=s-2*t
                    M=max((x for x in subsets(full^y) if is_m[x]),key=int.bit_count)
                    assert b[M]<=t and opt(G)[0]<=tau+h[y]+2*M.bit_count()<=2*(nu-b[M]+M.bit_count())<=2*opt(G)[1]
                    if not isconvex:
                        totals[4]+=1
                        if not supermod(h) and not supermod(b):
                            totals[5]+=1
                            if first is None:
                                first=([e for e in rim if H&edge(e)],stars,t,L,pc,cc)
                else:
                    totals[6]+=1
                    assert all(d[x]+e[x]<=sizes[x] or d[x]+e[x]-max(0,b[x]-t)-max(0,h[x]-(s-2*t))>=2 for x in range(full+1))
    print('rooted graphs on six vertices with nonempty rim, threshold counts',totals)
    print('first nonconvex on both sides, H, neighbors bitmask, threshold, rim, packing and cover clutters',first)

def obstruction():
    parts=[[0,1],[2,3],[4,5],[6,7],[8]]
    L=[tuple(sorted((u,v))) for i,part in enumerate(parts) for u in part for v in parts[(i+1)%5] if (u,v) not in {(3,4),(3,5)}]
    n=len(L)
    full=(1<<n)-1
    m=[0]*(full+1)
    for x in range(1,full+1):
        vertices={v for i,a in enumerate(L) if x>>i&1 for v in a}
        m[x]=x.bit_count() if len(vertices)==2*x.bit_count() else max(m[x^i] for i in bits(x))
    pc=clutter(n,lambda x:m[x]>=2)
    cc=clutter(n,lambda x:x.bit_count()>m[x])
    d,e=sequence(pc,n),sequence(cc,n)
    bad=[x for x in range(full+1) if d[x]+e[x]>x.bit_count()]
    minimal=min(bad,key=int.bit_count)
    print('numerical obstruction, P,C hyperedges',len(pc),len(cc),'full sequence lengths',d[full],e[full],'smallest failing set',[a for i,a in enumerate(L) if minimal>>i&1])
    assert (d[full],e[full])==(13,13) and minimal.bit_count()==4
    square=sum(1<<i for i,edge in enumerate(L) if edge in {(0,2),(0,3),(1,2),(1,3)})
    assert (d[square],e[square],m[square])==(2,3,2)
    for D in subsets(square):
        assert any(legal(cc,Y) and legal(pc,D^Y) for Y in subsets(D))==(D!=square)


def occurrences(n=5):
    edges=list(combinations(range(n),2))
    def edge(e):
        return 1<<edges.index(tuple(sorted(e)))
    triple=[sum(edge(e) for e in combinations(v,2)) for v in combinations(range(n),3)]
    @cache
    def opt(G):
        triangles=[z for z in triple if z&G==z]
        if not triangles:
            return 0,0
        return (1+min(opt(G^e)[0] for e in bits(triangles[0])),
                1+max(opt(G^z)[1] for z in triangles))
    count=passed=denied=nontrivial=0
    for G in range(1<<len(edges)):
        for U in range(1,(1<<n)-1):
            H=G & sum(edge((i,j)) for i,j in edges if not ((U>>i | U>>j)&1))
            if H==0:
                continue
            F=G^H
            B=[z for z in triple if z&G==z and z&H and z&F]
            if not B:
                continue
            nB=len(B)
            full=(1<<nB)-1
            tau,k=opt(H)
            s=2*k-tau
            assert s>=0
            pi=[0]*(full+1)
            new=[0]*(full+1)
            for X in range(1,full+1):
                e=X&-X
                tri=B[e.bit_length()-1]
                assert (tri&H).bit_count()==1
                pi[X]=pi[X^e]|(tri&H)
                new[X]=new[X^e]|(tri&F)
            old=list(bits(pi[full]))
            for t in range(s//2+1):
                count+=1
                def a(Y):
                    return tau-opt(H^Y)[0]
                def pack_cost(X):
                    return max(0,X.bit_count()-pi[X].bit_count()+k-opt(H^pi[X])[1]-t)
                def cover_cost(Y):
                    return max(0,Y.bit_count()-a(Y)-s+2*t)
                P=clutter(nB,lambda X:new[X].bit_count()==2*X.bit_count() and pack_cost(X)>0)
                C=clutter(nB,lambda X:cover_cost(pi[X])>0)
                A=clutter(len(old),lambda X:cover_cost(sum(z for i,z in enumerate(old) if X>>i&1))>0)
                d,e,f=sequence(P,nB),sequence(C,nB),sequence(A,len(old))
                feasible={}
                for X in range(full+1):
                    Y=pi[X]
                    code=sum(1<<i for i,z in enumerate(old) if z&Y)
                    bound=f[code]+X.bit_count()-Y.bit_count()
                    assert e[X]<=bound
                    choice=next((J for J in subsets(X) if legal(C,J) and legal(P,X^J)),None)
                    feasible[X]=choice is not None
                    if choice is None and all(feasible[X^i] for i in bits(X)):
                        assert d[X]+e[X]>X.bit_count() and e[X]==bound
                        assert d[X]+e[X]-pack_cost(X)-cover_cost(Y)>=1+k-opt(H^Y)[1]-t+2*opt(H^Y)[1]-opt(H^Y)[0]
                if choice is None:
                    denied+=1
                    continue
                passed+=1
                if P and C:
                    nontrivial+=1
                J=choice
                M=max((X for X in subsets(full^J) if new[X].bit_count()==2*X.bit_count()),key=int.bit_count)
                S=new[M]
                cp=pi[J].bit_count()+opt(H^pi[J])[0]+S.bit_count()+opt(F^S)[0]
                pp=opt(H^pi[M])[1]+pi[M].bit_count()+opt(F^S)[1]
                assert opt(G)[0]<=cp<=2*pp<=2*opt(G)[1]
    print('five-vertex occurrence cases',count,'feasible',passed,'both families nonempty among feasible',nontrivial,'infeasible',denied)

if __name__=='__main__':
    check_partition()
    scan()
    obstruction()
    occurrences()
