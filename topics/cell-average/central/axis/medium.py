"""Envelope certificates for all m from 400 to 9999."""
import numpy as np
from fractions import Fraction as Q
from math import isqrt

def variation(a):
    return (abs(a[0])+abs(a[-1])+np.sum(abs(np.diff(a))))/2

def calc(m):
    M=m*(2*m+1)
    j=np.arange(1.,m); i=m-j; C=i*(2*i+1)
    B=(j+1)*(2*j+1); b=j*(2*j-1)
    w=4*j+1; s=1-2*(j%2)
    p=np.r_[1.,np.cumprod((2*j-1)/(2*j))]
    r=p[-1]*(2*m-1)/(2*m)/p[-1:0:-1]
    g=C/(M*r*r)
    a=3*M*((2*j+1)*p[1:]/(M-B)+(2*j-1)*p[:-1]/(M-b))/(M-C)
    ea=3*a*(1/M+1/(M-C)+1/(M-B))
    v=3*w*r*M/(M-C)/(M-b)
    ev=3*v*(1/M+1/(M-C)+1/(M-b))
    q=v/(M-B)
    eq=3*q*(1/M+1/(M-C)+1/(M-b)+1/(M-B))
    def sign_test(v,ev,q,eq):
        c=s*v-w*np.r_[0,np.cumsum(s[:-1]*q[:-1])]
        e=ev+w*np.r_[0,np.cumsum(eq[:-1])]
        return np.sum(abs(c)+e),variation(s*c)+np.sum(e),np.sum((e+abs(c))/np.sqrt(j)),abs(np.sum(c))+np.sum(e)
    L,t,Z,E=sign_test(v,ev,q,eq)
    E+=1-(B[-1]-1)/(M+2)
    _,tp,Zp,_=sign_test(g*v,g*ev,g*q,g*eq)
    d0=B[-1]*(abs(np.sum(s*g*q))+np.sum(g*eq))
    # Absolute masses for numerical audit.
    assert min(p)>0 and np.sum(v+ev+B[-1]*(q+eq))<1000
    return np.array([np.sum(a+ea),variation(a)+np.sum(ea),
         (np.sum((a+ea)*C)+2*m)/(M-1),L,t,Z,E,tp,Zp,d0])

def up(x):
    return Q(1+isqrt(int(x*10**12)),10**6)

def check(m,b):
    A,T,d,L,t,Z,E=(Q(i,100) for i in b[:7])
    for j in range(1000):
        x=Q(j,1000); y=Q(j+1,1000)
        P=min(1,up(1/(3*m*x))) if x else 1
        V=1-d-t-Z*up(2*y)
        if x: V=max(V,1-d-Z*up(1/(3*x)))
        F=1-min(A,T+y*A)
        R=E+T+(1+t)*(1-F)+y*A*L
        assert V>0 and F>0 and V*F>P*R,(x,V,F,R,P)
    assert b[7]+Q(3,2)*b[8]+b[9]<100

if __name__=='__main__':
    assert np.finfo(np.float64).nmant==52
    limits=(68,12,11,570,16,44,11,2,22,11)
    check(400,limits)
    check(10000,(52,5,7,1000,19,31,19,19,31,30))
    top=np.zeros(10)
    for m in range(400,10000):
        top=np.maximum(top,calc(m))
        assert np.max(100*top-limits)<-.005,(m,top)
    print("PASS",top)
