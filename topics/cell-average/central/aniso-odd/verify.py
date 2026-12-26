"""Exclude the radial obstruction for all unequal weights on the finite rectangle.

Run with the path to the reviewed isotropic bessel/ directory as the argument.
"""
from decimal import Decimal, localcontext
from pathlib import Path
import ctypes
import subprocess
import sys
import tempfile

import numpy as np
from secant import defect


def getfunc(src):
    with tempfile.TemporaryDirectory(dir='.') as tmp:
        lib = Path(tmp,'sample.so').absolute()
        subprocess.run(['clang++', '-std=c++17', '-fPIC', '-shared', '-O3',
                        '-ffp-contract=off', '-I', str(src), 'wave_adapter.cpp',
                        '-o', str(lib)], check=True)
        fn = ctypes.CDLL(str(lib)).sample
    arr = np.ctypeslib.ndpointer(dtype=float,flags='C_CONTIGUOUS')
    fn.argtypes = [arr, ctypes.c_int, ctypes.c_int, arr, arr, arr, arr, arr]
    fn.restype = None
    return fn


def arrays():
    from table import tables
    from cardinal import card
    P,C,_ = card(16)
    assert P < 2 and 100*C < 35
    t = tables()
    ref = np.array([[-6.96402,-1.33651],[-2.88951,13.88122]])
    assert np.max(abs(t[64,:2,:]-ref)) < .00005
    assert np.max(abs(t)) < 60
    assert np.max(np.sum(np.abs(t)*.125**np.arange(37)[None,:,None],axis=1)) < 31
    w = np.arange(37)*8*.125**np.arange(37)
    assert np.max(np.sum(np.abs(t)*w[None,:,None],axis=1)) < 61
    with localcontext() as c:
        c.prec = 50
        nodes = []
        for i in range(-1000,2401):
            x = (Decimal(i)/100).exp()
            s = x/(1+x)
            l = 1/(1+x)
            nodes.append([s,l,s.ln(),l.ln()])
    return t,np.array(nodes, dtype=float)


def get(A,t,nodes,fn):
    n=len(A)
    y=np.r_[1,nodes[:,0],nodes[:,1]]
    r=np.empty((4,n,len(y)))
    logy = np.r_[0., nodes[:,2],nodes[:,3]]
    with localcontext() as c:
        c.prec = 50
        logA = np.array([Decimal(float(x)).ln() for x in A], dtype=float)
    fn(t,n,len(y),A,logA,y,logy,r)
    D=r[0]+1j*r[1]
    Q=(r[2]+1j*r[3])*A[:,None]
    h,l=nodes[:,0], nodes[:,1]
    P=D[:,1:len(h)+1]
    a=P*h/(1+h)
    f=P.imag/(np.pi*A[:,None]**2)
    return (D[:,0].copy(),Q[:,0].copy()/2,
            np.vstack([a.real,a.imag,f]),
            D[:,len(h)+1:].copy(),Q[:,len(h)+1:].copy())


def weight(r,D,Q):
    return r*D+(1-r)*Q


def kernels(A,data,nodes,r,s):
    D,Q,AA,R,S=data
    h,l=nodes[:,0],nodes[:,1]
    J=l*(1+h); K=h*(1+l)
    Hr=weight(r,D,Q);Hs=weight(s,D,Q)
    L=(1-s)+s*K
    Y=S+(2*s*l/L)*R
    psi=(Y.imag*Hs[:,None].real-Y.real*Hs[:,None].imag)/(np.pi*A[:,None]**2*L)
    w=J/(1-r+r*J)
    yp=Y*(K/L/(1+h)/(1+l))
    return Hr, Hs, AA, psi*w, (yp.real*w), (yp.imag*w)


def product(k,i,j,nrows):
    F,G,P,Q,U,V=k
    I=slice(i.start,i.stop)
    M=slice(i.start+nrows,i.stop+nrows)
    N=slice(i.start+2*nrows,i.stop+2*nrows)
    F=F[i,None]
    X=(P[I]@Q[j].T); Y=(P[M]@Q[j].T)
    T=(P[N]@U[j].T)+1j*(P[N]@V[j].T)
    return F*G[None,j],.01*(X+1j*Y+F*T)


def phase(z):
    return z/abs(z)


def makegrid(R):
    grids=[(1,2,1/64),(2,4,1/32),(4,8,1/16),(8,R,1/8)]
    A=[];parts=[];k=0
    for lo,hi,h in grids:
        p=np.arange(lo-15*h,hi+16*h,h)
        A.extend(p);parts.append((p,h,slice(k,k+len(p))));k+=len(p)
    return np.array(A),parts


WMAX=.06



def safe(v):
    h=np.arange(1,2049)/2048
    right=2*v*h/(1-v*(1-h)**2)/(1+h-1/2048)**2
    return 1.-np.mean(right)-1e-8


def generate():
    k=2**20; q=0;t=[0.]
    while q<k:
        low=q;hi=k+1
        while low+1<hi:
            x=(low+hi)//2
            u=q/k;v=x/k
            if defect(u,v)[0] < WMAX and 1-u+1/256<=1.36*(1-v+1/256):low=x
            else:hi=x
        assert low>q
        q=low;t.append(q/k)
    assert t[-1] == 1
    assert all(0 <= u < v <= 1 and defect(u,v)[0] < WMAX for u,v in zip(t,t[1:]))
    return t


def base(A,B,r,s):
    return np.sqrt(A[:,None]*B[None,:])*(r+(1-r)*A[:,None])*(s+(1-s)*B[None,:])


def margin(A,B,a,b,lo,hi,mul):
    mask=(A[:,None]>=B[None,:]-16*(a+b))
    cut=(A[15:-16,None]+a>=B[None,15:-16])
    ang=0
    active=np.s_[15:-15,15:-15]
    for F,S,r,s in (lo,hi):
        c=phase(F[active])
        ang=ang+c[1:,1:]+c[:-1,:-1]
    v=phase(ang).conj()
    # Test both weight endpoints with one common direction on each spatial cell.
    def one(A0):
        F,S,r,s=A0
        t=r*s
        Z=F*mul+t*S
        root=base(A,B,r,s)
        def low(X):
            def top(Y,i,j):
                use=(slice(i,len(A)-i),slice(j,len(B)-j))
                return np.max((abs(Y)/root[use])[mask[use]])
            Y=np.diff(X,n=2,axis=0)
            m=top(Y,1,0);n=top(np.diff(X,n=2,axis=1),0,1)
            p=top(np.diff(Y,n=2,axis=1),1,1)
            return .35*(m+n)+.35**2*p
        R=root[active]
        def lower(Z):
            X=Z[active]/R
            lo=np.inf
            for y in (X[:-1,:-1],X[1:,:-1],X[1:,1:],X[:-1,1:]):
                lo=min(lo,np.min((y*v).real[cut]))
            err=1.6*low(Z)
            return np.array([lo-err,lo,err])
        return np.r_[lower(Z),lower(F)]
    assert np.max(abs(v)) < 1.00001
    return np.minimum(one(lo),one(hi))

def run(src):
    assert __debug__ and np.finfo(np.float64).nmant == 52
    sys.path.insert(0,str(src))
    tgrid = generate()
    print(len(tgrid), "weight anchors")
    A,parts = makegrid(256)
    t,X = arrays()
    data = get(A,t,X,getfunc(src))
    wins = []
    for mode in [0,1]:
        prev = None
        for v in tgrid:
            r,s = ((1,v) if mode==0 else (v,1))
            P = kernels(A,data,X,r,s)
            ans = []
            cur = {}
            for idx,(a,m,i) in enumerate(parts):
                for idy,(b,n,j) in enumerate(parts[:idx+1]):
                    k = (idx,idy)
                    cur[k] = (*product(P,i,j,len(A)),r,s)
                    if prev is not None:
                        ans.append(margin(a,b,m,n,prev[k],cur[k],safe(v)))
            if prev is not None:
                estimates = np.array(ans)
                minimum = min(np.min(estimates[:,0]),np.min(estimates[:,3]))
                assert np.isfinite(estimates).all() and minimum > .27
                print(f"{mode} through {v:.7f}   {minimum:.6f}",flush=True)
                wins.append(minimum)
            prev = cur
    print(f"PASS {len(wins)} interval tests, smallest margin {min(wins):.6f}")


if __name__ == '__main__':
    run(Path(sys.argv[1]).resolve())
