"""Samples of both radial projections. Run from this folder."""
import numpy as np
import ctypes as ct
import subprocess
from decimal import Decimal, localcontext
from pathlib import Path
from tempfile import TemporaryDirectory
import time

LOW=-1500
UP=2600
def nodes():
    with localcontext() as c:
        c.prec=60
        x=[1/(1+(-Decimal(i)/100).exp()) for i in range(-2700,2701)]
        f=np.array([int(round((2**60)*p)) for p in x]+[2**60],dtype=np.int64)
        h=np.array(x[2700+LOW:2701+UP],dtype=float)
        l=np.array(x[2700-UP:2701-LOW][::-1],dtype=float)
    return f,h,l

def profiles(a,grid,rev=False):
    with TemporaryDirectory(dir='.') as d:
        out=Path(d,'state.so').absolute()
        subprocess.run(['clang++','-std=c++20','-O3','-ffp-contract=off','-fPIC',
                        '-shared','state.cpp','-o',str(out)],check=True)
        fn=ct.CDLL(str(out)).fillstate
    i=np.ctypeslib.ndpointer(dtype=np.int64,flags='C_CONTIGUOUS')
    j=np.ctypeslib.ndpointer(dtype=float,flags='C_CONTIGUOUS')
    fn.argtypes=[ct.c_int]*4+[i,i,j,j]
    fn.restype=None
    aa=np.array(a*64,dtype=np.int64)
    assert np.all(aa/64==a)
    n=len(a)
    term=np.empty((2,n))
    z=np.empty((5,n,UP-LOW+1))
    low,high=(-UP,-LOW) if rev else (LOW,UP)
    fn(n,len(grid)-1,2700+low,2700+high,grid,aa,term,z)
    if rev:z=z[:,:,::-1].copy()
    return a[:,None],term[0,:,None],term[1,:,None],*z

def factors(logratio,second,rows,cols,h,l):
    # lambda=(1-t)/t. Endpoints use lambda = 0, infinity contract.
    lamb=float((Decimal(logratio)/8).exp())
    a,j,k,D,H,R,_,_=rows
    b,p,q,_,C,E,F,G=cols
    J=l*(1+h)
    K=h*(1+l)
    fac=0.02/((1+h)*(1+l))
    if not second:
        w=b*(lamb/2)
        Z=1+w*w
        U=(1+lamb)/Z
        beta=(p-w*q)/Z
        g=fac*(K/(K+lamb))
        d=2*l/(K+lamb)
        # column C and perpendicular column E
        V=(b*(F+w*G)+d*(C+w*E))*U*g
        T=((G-w*F)+(d/b)*(E-w*C))*beta*g
        return H,D,T,V
    w=a*(lamb/2)
    U=(1+lamb)/(1+w*w)
    g=fac*(J/(J+lamb))
    d=2*l/K
    return (H+w*R)*U*g,D*g,(G+(d/b)*E)*p,b*F+d*C

def prod(z):
    H,D,T,V=z
    return H@T.T+D@V.T

def grid(top=513,cap=.25):
    a=[];groups=[];start=0
    x=1;d=1/64
    while x<top:
        y=min(2*x,top) if d<cap else top
        u=np.arange(x-15*d,y+16*d,d)
        a.extend(u)
        groups.append((u,d,slice(start,start+len(u))))
        start+=len(u)
        x=y;d=min(d*2,cap)
    return np.array(a),groups
def clip(data,sl):
    return tuple(y[sl] for y in data)
def setup(n=513):
    tic=time.monotonic()
    x,h,l=nodes()
    a,g1=grid(n,.5)
    b,g2=grid(n,.25)
    B=profiles(b,x,True)
    A=profiles(a,x)
    print('grid',a.shape,b.shape,'setup',time.monotonic()-tic,flush=True)
    return A,B,g1,g2,h,l
if __name__=='__main__':
    A,B,x,y,h,l=setup()
    for mode in [False,True]:
      for k in [-232,-55,-32,-24,-12,0,8,24]:
        tic=time.monotonic()
        z=factors(k,mode,A,B,h,l)
        t0=time.monotonic()
        m=prod(z)
        t1=time.monotonic()
        v=np.where(A[0]>=B[0].T,m,1e8)
        i,j=np.unravel_index(v.argmin(),v.shape)
        print(int(mode),k,'min %.7f a %.4g b %.4g max %.5g f %.4g p %.4g'%(
            v[i,j],A[0][i,0],B[0][j,0],np.max(m),t0-tic,t1-t0),flush=True)
