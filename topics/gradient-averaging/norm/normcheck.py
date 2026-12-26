"""Check the norm candidate with exact rational arithmetic. Requires only Python 3."""
from fractions import Fraction as F
from pathlib import Path
import json
def load(name):
    return json.loads(Path(__file__).with_name(name).read_text())
def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))
def sub(a,b):
    assert len(a)==len(b)
    return [x-y for x,y in zip(a,b)]
def mul(c,a):
    return [c*x for x in a]
def sq(a):
    return dot(a,a)
H=[F(14,9),F(11,6),F(978,719)]
S=sum(H)
D=S+1
B=1/D**2
eps=F(1,500)
def positions(x,g):
    X=[x]
    for i,a in enumerate(H):
        X.append(sub(X[-1],mul(a,g[i])))
    return X+[[F(0)]*len(x)]
def dual():
    data=load('norm-upper.json')
    assert list(map(F,data['h']))==H
    assert F(data['epsilon'])==eps
    a=F(data['multiplier'])
    assert a>0
    assert B+a*eps < (1+F(3,10**9))*B < 1/(D+F(1,10**14)-F(3,40))**2
    A=[list(map(F,v)) for v in data['lambda']]
    assert len(A)==5 and all(len(v)==5 for v in A)
    for i in range(5):
        assert A[i][i]==0 and min(A[i])>=0
        assert sum(A[i])==sum(A[j][i] for j in range(5))
    def Q(z):
        t,*vs=z
        g=[[v] for v in vs]+[[F(0)]]
        X=positions([t],g)
        k=g[3]
        E=sq(g[0])-sq(k)+sum(sq(sub(g[i],k)) for i in range(3))
        val=(B+a*eps)*t*t-sq(k)-a*E
        for i in range(5):
            for j in range(5):
                val+=A[i][j]*(dot(g[j],sub(X[i],X[j]))+sq(sub(g[i],g[j]))/2)
        return val
    u=[[F(int(i==j)) for i in range(5)] for j in range(5)]
    M=[[(Q(v)+Q(w)-Q(sub(v,w)))/2 for w in u] for v in u]
    for i in range(5):
        p=M[i][i]
        print('pivot',p)
        assert p>0
        for j in range(i+1,5):
            for l in range(i+1,5):
                M[j][l]-=M[j][i]*M[i][l]/p
    print('Dual positive definite, all flows balanced.')
def constants():
    q=F(3,40)
    c=F(1,200)
    a=F(11,100)
    assert 1<min(H) and max(H)<2 and H[-1]>F(13,10)
    assert 5<D<6 and D-q>5
    assert eps*D**2<q
    assert (1/D-eps-a)>0 and (1/D-eps-a)**2>eps
    assert 1/D**2>q/5
    assert (H[-1]-1-q)*c>eps/2
    assert 2*a>q+c*S**2
    z=F(1,10**14)
    rho=F(1,20)
    b=F(11,10000)
    assert 1/D-eps-a-2*z>0 and (1/D-eps-a-2*z)**2>eps
    assert eps*D**2+z<q
    assert 1/F(25)+eps<F(21,100)**2
    assert F(21,100)+z+rho/5<F(1,4)
    assert (1+rho)*(eps/2+3*z)<b<rho*(F(1,36)-2*z-q/20)
    assert 2*a-q/16>F(1,5)
    print('Uniform constants pass.')

def lower():
    data=load('norm-lower.json')
    assert list(map(F,data['h']))==H
    x=list(map(F,data['x0']))
    g=[list(map(F,d)) for d in data['g']]+[[F(0)]*len(x)]
    f=list(map(F,data['f']))+[F(0)]
    assert len(g)==len(f)==5 and all(len(v)==len(x) for v in g)
    X=positions(x,g)
    assert sq(g[3])==1 and X[3]==g[3]
    assert all(dot(xi,gi)-sq(gi)/2==fi for xi,gi,fi in zip(X,g,f))
    assert sq(sub(x,mul(-F(1,10**14),g[0])))<D**2
    assert all(dot(sub(g[0],gi),g[0])>=0 for gi in g)
    print('D²−||x0||²',D**2-sq(x))
    assert 0<sq(x)<D**2
    sl={}
    for i in range(5):
        for j in range(5):
            if i==j: continue
            sl[i,j]=f[i]-f[j]-dot(g[j],sub(X[i],X[j]))-sq(sub(g[i],g[j]))/2
    print('min interpolation slack',min(sl,key=sl.get),min(sl.values()))
    assert len(sl)==20 and min(sl.values())>=0
    assert sum(t>0 for t in sl.values())==12
    print("Lower certificate passes. 20 ordered comparisons, 12 strict.")
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    dual()
    constants()
    lower()
