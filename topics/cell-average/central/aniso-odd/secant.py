"""Deterministic one-dimensional upper sums for interpolation in the weight."""
import numpy as np
from math import sqrt

def grid():
    # Increasing nodes near zero, reflected for the upper half.
    p = np.array([(1+j/64)*2.**(-i) for i in range(128,1,-1) for j in range(64)]+[.5])
    return np.r_[p,(1-p[:-1])[::-1]], np.r_[(1-p)[:-1],p[::-1]], np.r_[np.diff(p),np.diff(p)[::-1]]

def defect(u,v):
    assert 0<=u<v<=1
    h,l,dx=grid()
    h,H=h[:-1],h[1:]
    l,L=l[1:],l[:-1]
    j,J=l*(1+h),L*(1+H)
    k=h*(1+l)
    K=H*(1+L)
    def factor(d):
        x=1-u+u*d
        y=1-v+v*d
        return dx*(v-u)**2/(x*y*(np.sqrt(x)+np.sqrt(y))**2),x,y
    w,x,y=factor(j)
    c=2+1.8*J*(min(256,1/(1-v)) if v<1 else 256)
    er=np.sum(w*(H**2*np.minimum(6*np.sqrt(np.sqrt(L)/k),8.4*np.sqrt(L)/k)+2.88*c*H*np.sqrt(L)/k+
                    4*L*(2*H**2+1.44*J*H)/k**2))
    w,x,y=factor(k)
    e=1 if v<=.5 else (16 if v==1 else min(16,1/(2*sqrt(v*(1-v)))))
    p=2*L*(1+L**2*(u/x+2*v/y))
    es=np.sum(w/j*(2*(np.minimum((4.2+2.2*K*e)*np.sqrt(L),4.2*e*K)+
                         4*L*np.minimum(2,4.2*H*e)) +
                   5.76*H*L**2*np.sqrt(L)+4*H**2*p))
    return max(er,es)*1.000001+.0001, er, es
