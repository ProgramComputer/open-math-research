from fractions import Fraction as F
from pathlib import Path
import sys
import json

def solve(A, b):
    A = [[F(x) for x in row] + [F(y)] for row,y in zip(A,b)]
    for j in range(len(b)):
        i = next(i for i in range(j,len(b)) if A[i][j])
        A[i],A[j]=A[j],A[i]
        A[j]=[v/A[j][j] for v in A[j]]
        for i in range(len(b)):
            if i!=j:
                A[i]=[a-A[i][j]*c for a,c in zip(A[i],A[j])]
    return [row[-1] for row in A]

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mul(a,B): return [dot(a,c) for c in zip(*B)]
def resolvent(A): return [[23*(i==j)-v for j,v in enumerate(row)] for i,row in enumerate(A)]
M=[[1,2,1,4],[-1,0,1,0],[1,-2,1,0],[-1,2,0,3]]
V=[1,-1,1,-1]
B=[1,0,0,1]
X=[[1,1,0,2],[-1,1,0,0],[1,0,0,1],[0,0,0,0]]
M1=resolvent(M)
Z=solve(list(zip(*M1)),B)
W=[a+dot(row,solve(M1,V)) for a,row in zip([1,-1,1,0],X)]
def G(u):
    R=[[2,2,u,1],[-2,0,-u,-1],[2,-2,u,1],[-2,2,-u,-1]]
    A=[a+b for a,b in zip([2,0,u,1],mul(Z,R))]
    T=[[u,u,u*u,u],[-u,u,-u*u,-u],[2*u,0,3*u*u+u**3,2*u],[0,0,u**3,u*u]]
    return dot(A,solve(resolvent(T),W))
D=[279841,-24334,-47610,-8993,1495,437,-44,2]
N=[17087827721671,4131108827463,469677578693,-89868795758,-22885968829,1507856310,-256018014]
def ev(P,u):return sum(c*u**i for i,c in enumerate(P))
for u in map(F, range(2,14)):
    assert (G(1)-G(u))*ev(D,u)*1022062472 == ev(N,u)*(1-u)
print('weighted tail resolvent identity at 12 distinct rational points')
h=[]
for i in range(46):
    h.append(((F(N[i],1022062472) if i<len(N) else F(0))-sum(D[j]*h[i-j] for j in range(1,min(i+1,len(D)))))/D[0])
a=[v*F(101,50)**i for i,v in enumerate(h)]
assert all(F(1,20)<=a[i]<=a[i+5] for i in range(6,41))
assert 400*F(964,1000)**266+F(119,1000)*F(975,1000)**266+F(597,1000)*F(973,1000)**266 < F(1,20)
print('scaled tail seeds and formal window closing inequality')
d=Path(sys.argv[1])
rows=json.loads((d/'finite.json').read_text())
assert [r['cap'] for r in rows] == list(range(85,266))
for row in rows:
    n,a,b=(row[x] for x in ('length','a','b'))
    q=list(map(int,row['coefficients']))
    assert len(q)==n+1 and q[0]==1 and min(q)>0
    A,B,C=[sum(q[k]*p*a**(k-j)*b**(n-k) for k in range(j,n+1) for p in [1 if j==0 else k if j==1 else k*(k-1)]) for j in range(3)]
    assert B*B-A*C==int(row['laguerre'])<0
print('181 finite table rows checked via integer Laguerre arithmetic')
from collections import defaultdict
from itertools import chain
def add(x,y): return tuple(a+b for a,b in zip(x,y))
zero=(0,0,0)
def emit(dst,key,q,d,a,b):
    A,B,C=q
    if d==0: q=(b*b*A,b*b*B,b*b*C)
    elif d==1: q=(a*b*A,a*b*B+b*b*A,a*b*C+b*b*B)
    else: q=(a*a*A,a*a*B+2*a*b*A,a*a*C+2*a*b*B+b*b*A)
    dst[key]=add(dst.get(key,zero),q)

# Entry lists expand into monomials u^k t^d.
def free(*degrees): return [(0,i) for i in degrees]
m=[[free(0),free(0,0),free(0),free(0,0,0,0)],
   [free(1),free(0,1),free(0),free(0,0,1,1)],
   [free(2),free(1,1),free(0),free(0,1,1,2)],
   [free(1),free(0,0),[],free(0,0,0,0,1)]]
r=[[free(0,0),free(0,0),[(1,0)],free(0)],
   [free(1,1),free(0,1),[(1,1)],free(1)],
   [free(2,2),free(1,1),[(1,2)],free(2)],
   [free(1,1),free(0,0),[(1,1)],free(1)]]
t=[[[(1,0)],[(1,0)],[(2,0)],[(1,0)]],
   [[(1,1)],[(1,0)],[(2,1)],[(1,1)]],
   [[(1,0)]*2,[],[(2,0)]*3+[(3,0)],[(1,0)]*2],
   [[],[],[(3,0)],[(2,0)]]]
x=[[free(0),free(0),[],free(0,0)],
   [free(1),free(0),[],free(0,1)],
   [free(0),[],[],free(0)],
   [[],[],[],[]]]
z=[[] for _ in range(4)]
mat=[A+B+C for A,B,C in chain(zip(m,r,[z]*4),zip([z]*4,t,x),zip([z]*4,[z]*4,m))]
trans=[[ (j,k,e) for j,terms in enumerate(row) for k,e in terms] for row in mat]
ends=[0,1,2,1,0,1,0,None,0,1,2,1]
starts={(0,0):(1,0,0),(3,0):(1,0,0),(4,0):(2,0,0),(6,1):(1,0,0),(7,0):(1,0,0)}
allrows=rows+json.loads((d/'finite-lean/small-marked.json').read_text())
assert sorted(row['cap'] for row in allrows)==list(range(9,266))
groups=defaultdict(list)
for row in allrows:
    groups[row['a'],row['b']].append(row)
for (a,b),group in groups.items():
    state=starts
    targets=defaultdict(list)
    for row in group:
        assert 2*(row['cap']+1)>3*row['length']-2
        targets[row['length']].append(row)
    for n in range(1,max(targets)+1):
        if n in targets:
            f={}
            for (i,k),q in state.items():
                if ends[i] is not None:
                    emit(f,(i//4,k),q,ends[i],a,b)
            for row in targets[n]:
                jet=f[0,0]
                for (phase,k),q in f.items():
                    if phase and k>row['cap']:
                        jet=add(jet,(-a*q[0],-a*q[1]-b*q[0],-a*q[2]-b*q[1]))
                else:
                    # multiply all unmarked terms by b to match the factor for inserting a marked component weight.
                    jet=tuple(j+(b-1)*v for j,v in zip(jet,f[0,0]))
                v,s,h=jet
                assert s*s-2*v*h < 0, (row['cap'],n)
        out={}
        for (i,k),q in state.items():
            for j,l,e in trans[i]:
                emit(out,(j,k+l),q,e,a,b)
        state=out
print('Independent marked transfer regenerates strict negative sign for all caps 9–265')

def smallcap(n,cap,a,b):
    def slide(state, rail):
        i,j,joined=state
        if rail:
            return (i+1,i+1,True) if joined else (i+1,j,False),0
        return (0,j,False),int(i>0 and not joined)
    def rung(state,on):
        i,j,joined=state
        if not on: return state
        k=(i if joined else i+j)+1
        return k,k,True
    state={(0,0,False):(1,0,0),(1,1,True):(1,0,0)}
    for _ in range(1,n):
        for flip in (False,True):
            out={}
            for (i,j,c),jet in state.items():
                for rail in (False,True):
                    ((u,v,joined),exponent)=slide((j,i,c) if flip else (i,j,c),rail)
                    if max(u,v)<=cap: emit(out,(v,u,joined) if flip else (u,v,joined),jet,exponent,a,b)
            state=out
        out={}
        for key,jet in state.items():
            for on in (False,True):
                key2=rung(key,on)
                if max(key2[:2]) <= cap:
                    out[key2]=add(out.get(key2,zero),jet)
        state=out
    out={}
    for (i,j,c),jet in state.items():
        emit(out,0,jet,int(i>0)+int(j>0)-int(c),a,b)
    return out[0]
for s,n,a,b in [(6,89,-33,5),(7,8,-4,1),(8,8,-4,1)]:
    v,f,h=smallcap(n,s,a,b)
    assert f*f-2*v*h < 0
print('Independent capped transfer regenerates strict negative sign for caps 6, 7, 8')

from itertools import permutations
from math import prod
from re import findall
def det(A):
    return sum((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
               *prod(A[i][p[i]] for i in range(4)) for p in permutations(range(4)))
for u in map(F, range(2,18)):
    T=[[u,u,u*u,u],[-u,u,-u*u,-u],[2*u,0,3*u*u+u**3,2*u],[0,0,u**3,u*u]]
    assert det(resolvent(T))==ev(D,u)
    assert (G(1)-G(u))*ev(D,u)*1022062472==ev(N,u)*(1-u)
print('determinant and weighted-tail identities by polynomial degree bound')

# Compute x^35 modulo the order-seven characteristic polynomial independently.
var=F(101,50)
factor=[-F(D[i],D[0])*var**i for i in range(1,8)][::-1]
basis = [(F(1),) + (F(0),)*6]
for k in range(35):
    remainder=basis[-1]
    basis.append(tuple(j*remainder[-1]+(remainder[i-1] if i else 0) for i,j in enumerate(factor)))
stride=(d/'large-lean/StrideRec.lean').read_text().split('theorem rec35',1)[1].split(' := by',1)[0]
w=[F(int(p),int(q)) for p,q in findall(r'\((-?\d+) / (\d+) : ℚ\)',stride)][::-1]
assert len(w)==7
assert tuple(sum(w[j]*basis[5*j][i] for j in range(7)) for i in range(7))==basis[35]
w[-1]-=1
assert all(sum(w[j:])>0 for j in range(7))
print('stride-five recurrence and all suffix-sum weights independently checked')
def literal(width,tv):
    edges=[(2*i,2*i+1) for i in range(width)]
    edges.extend((2*i+j,2*i+2+j) for i in range(width-1) for j in (0,1))
    result=defaultdict(int)
    for mask in range(1<<len(edges)):
        comp=[{i} for i in range(2*width)]
        count=[0]*(2*width)
        for i,(a,b) in enumerate(edges):
            if (mask>>i)&1:
                pa=next(j for j,c in enumerate(comp) if a in c)
                pb=next(j for j,c in enumerate(comp) if b in c)
                if pa!=pb:
                    comp[pa].update(comp[pb])
                    comp[pb].clear()
                    count[pa]+=count[pb]
                    count[pb]=0
                count[pa]+=1
        occupied=sum(c>0 for c in count)
        for sites,k in zip(comp,count):
            if sites:
                result[k]+=tv**(occupied-(k>0))
    return result
for tv in [-1,1,2]:
    state=starts
    for n in range(1,5):
        f=defaultdict(int)
        for (i,k),q in state.items():
            if i>=4 and ends[i] is not None:
                f[k]+=q[0]*tv**ends[i]
        assert f==literal(n,tv)
        out={}
        for (i,k),q in state.items():
            for j,l,e in trans[i]:
                emit(out,(j,k+l),q,e,tv,1)
        state=out
print('direct edge-subset enumeration matches every marked coefficient through width 4 at t = -1, 1, 2')
def evaluate_matrix(z,u,tv):
    return [[sum(u**k*tv**e for k,e in terms) for terms in row] for row in z]
def row_norm(a,q):
    return sum(abs(v)*w for v,w in zip(a,q))
def col_norm(a,q):
    return max(F(abs(v),w) for v,w in zip(a,q))
def mixed(A,q,p):
    return max(row_norm(row,p)/w for row,w in zip(A,q))
for c,tv,Q,P,Lm,L,Cb in [
    (F(9,8),-1,[1000,276,386,770],[358,358,1000,266],F(51,10),F(53,8),F(1779,50)),
    (F(4),-1,[1000,276,386,770],[168,168,1000,625],F(51,10),F(119),F(143,500)),
    (F(5,4),1,[1]*4,[337,337,1000,293],F(8),F(33,4),F(200))]:
    assert mixed(evaluate_matrix(m,c,tv),Q,Q)<=Lm
    assert mixed(evaluate_matrix(t,c,tv),P,P)<=L
    c1=row_norm([2,0,c,1],P)+row_norm([1,0,0,1],Q)*mixed(evaluate_matrix(r,c,tv),Q,P)/(L-Lm)
    c2=col_norm([1,tv,1,0],P)+mixed(evaluate_matrix(x,c,tv),P,Q)*col_norm([1,tv,tv**2,tv],Q)/(L-Lm)
    assert (cb:=c1*c2/L)<=Cb
    if tv==-1:
        q=L/23
        if c==F(9,8):
            assert cb/((c-1)*(1-q))<400
            assert (F(20167,10000)/c)**2*q < F(963,1000)**2
        else:
            assert cb*q/((c-1)*(q-1))<F(119,1000)
            assert (F(20167,10000)/c)**5*q**2 < F(975,1000)**5
assert 10000*F(807,1000)**266+400*F(963,1000)**266+F(119,1000)*F(975,1000)**266+F(593,1000)*F(961,1000)**266<F(1,20)
print('paper weighted norm inequalities, short and long rates, and analytic closing bound checked exactly')
