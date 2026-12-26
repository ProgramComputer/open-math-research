import numpy as np
from table import tables, D, localcontext
import subprocess, ctypes, tempfile, pathlib
def arrays():
    t=tables()
    R=np.array([[-6.96402,-1.33651],[-2.88951,13.88122]])
    assert np.max(abs(t[64,:2,:]-R))<.00005
    assert np.max(abs(t))<60
    assert np.max(np.sum(np.abs(t)*0.125**np.arange(37)[None,:,None],axis=1))<31
    w=np.arange(37)*8*.125**np.arange(37)
    assert np.max(np.sum(np.abs(t)*w[None,:,None],axis=1))<61
    with localcontext() as c:
        c.prec=50
        nodes=[]
        for i in range(-1200,2001):
            x=(D(i)/D(100)).exp()
            s=x/(1+x); r=1/(1+x)
            nodes.append([s,r,s.ln(),r.ln()])
        nodes=np.array(nodes,dtype=float)
    return t,nodes

def getfunc():
    with tempfile.TemporaryDirectory(dir='.') as tmp:
        filename=pathlib.Path(tmp,'profiles.so').absolute()
        subprocess.run(['clang++','-std=c++17','-ffp-contract=off','-O3','-fPIC','-shared','profiles.cpp','-o',filename],check=True)
        code=ctypes.CDLL(str(filename))
    func=code.profiles
    p=np.ctypeslib.ndpointer(dtype=float,flags='C_CONTIGUOUS')
    func.argtypes=[p,ctypes.c_int,ctypes.c_int,p,p,p,p]
    func.restype=None
    return func
def wave(t,a):
    idx=(a*4+.5).astype(int)
    assert idx.min()>=3 and idx.max()<=1040
    dx=a-.25*idx
    ans=np.zeros(len(a),complex)
    for k in range(36,-1,-1):
        ans=ans*dx+t[idx,k,0]+1j*t[idx,k,1]
    return ans
def compute(A,t,nodes,func):
    A=np.asarray(A,dtype=float)
    D0=wave(t,A)
    with localcontext() as c:
        c.prec=50
        logs=np.array([D(float(a)).ln() for a in A],dtype=float)
    n=len(A)
    Z=np.zeros((4,n,n))
    for k in range(0,len(nodes),256):
        X=nodes[k:k+256]
        r=np.zeros((6,n,len(X)))
        func(t,n,len(X),A,logs,X,r)
        Z[0]+=r[0]@r[3].T;Z[1]+=r[1]@r[3].T
        Z[2]+=r[2]@r[4].T;Z[3]+=r[2]@r[5].T
    F=np.outer(D0,D0)
    S=.01*((Z[0]+1j*Z[1])+D0[:,None]*(Z[2]+1j*Z[3]))
    return F,S
