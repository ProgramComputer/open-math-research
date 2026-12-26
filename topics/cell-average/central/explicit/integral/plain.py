"""Repeat certify.py using explicit dot products in C++."""
import certify
import numpy as np
from panels import TemporaryDirectory, Path, ct, subprocess
import sys

def library():
    with TemporaryDirectory(dir='.') as d:
        out=Path(d,'dots.so').absolute()
        subprocess.run(['clang++','-std=c++20','-O3','-ffp-contract=off','-pthread',
                        '-shared','-fPIC','plain.cpp','-o',str(out)],check=True)
        fn=ct.CDLL(str(out)).multiply
    j=np.ctypeslib.ndpointer(dtype=float,flags='C_CONTIGUOUS')
    fn.argtypes=[ct.c_int]*4+[j,j,j]
    fn.restype=None
    return fn

def explicit(f,threads):
    def apply(z):
        H,D,T,V=z
        a,b=H.shape[0],T.shape[0]
        left=np.pad(np.hstack((H,D)),((0,(-a)%8),(0,0)))
        right=np.pad(np.hstack((T,V)),((0,(-b)%16),(0,0)))
        n,k=left.shape
        m=right.shape[0]
        assert right.shape==(m,k) and max(n,m)*k<2**31 and n*m<2**31
        right=right.reshape(m//16,16,k).transpose(0,2,1).copy(order='C')
        c=np.empty((n,m))
        f(n,m,k,threads,left,right,c)
        return c[:a,:b].copy()
    return apply

if __name__=='__main__':
    workers=int(sys.argv[1]) if len(sys.argv)>1 else 3
    assert 1<=workers<=16
    certify.prod=explicit(library(),workers)
    certify.verify()
