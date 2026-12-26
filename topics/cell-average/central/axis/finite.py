"""Axis proof for 2 <= m < 400. Run python -B finite.py."""
from fractions import Fraction
import numpy as np


def cap(m):
    C=m*(2*m+1)
    def f(d):
        z=C+Fraction(d,10)
        return sum((4*i-1)*z*(m-i+1)*(2*m-2*i+1)/
              ((z-i*(2*i+1))*(z-(i-1)*(2*i-1))*(z-(m-i+1)*(2*m-2*i+1)))
              for i in range(1,m+1))
    return next(d for d in range(30 if m>=20 else 10,41) if f(d)<1)/10

def data(m):
    j=np.arange(1.,m); i=m-j; p=np.r_[1.,np.cumprod((2*j-1)/(2*j))]
    C=i*(2*i+1); M=m*(2*m+1); B=(j+1)*(2*j+1); b=j*(2*j-1)
    r=p[-1]*(2*m-1)/(2*m)/p[-1:0:-1]
    g=C/(M*r*r); w=4*j+1
    s=1-2*(j%2)
    def coeff(d):
        z=M+d
        D=(2*j+1)*p[1:]/((M-B)+d)+(2*j-1)*p[:-1]/((M-b)+d)
        a=s*d*(z-1)/((M-C)+d)*D
        v=w*d*r*z/((M-C)+d)/((M-b)+d)
        q=v/((M-B)+d)
        k=np.r_[1.,s*v-w*(1/(z-1)+np.r_[0.,np.cumsum((s*q)[:-1])])]
        assert np.sum(v+B[-1]*q)<100 and np.sum(abs(a))<5
        e=s*g*q
        h=np.r_[z/(z-1)+sum(e),s*g*v+w*np.cumsum(e[::-1])[::-1]]
        return np.r_[a[::-1],1.],k,h
    def errors(length):
        z=M
        D=(2*j+1)*p[1:]/(z-B)+(2*j-1)*p[:-1]/(z-b)
        a=(z-1)/(z-C)*D
        v=w*r*z/(z-C)/(z-b)
        q=v/(z-B)
        ea=a*(1/(z-C)+1/(z-B))
        ev=v*(1/(z-C)+1/(z-b))
        eq=q*(1/(z-C)+1/(z-b)+1/(z-B))
        ek=ev+(B[-1]-B)*eq
        eh=(1/(z-1)**3+np.sum(g*(ev+B*eq)))
        return (length**2/4)*np.array([np.sum(ea),np.sum(ek)+B[-1]/(z-1)**3,eh])+1.e-8
    return coeff,errors

def angles(m,k):
    a=np.arange(m*k+1)*(3.141592653589793/(2*m*k))
    c=np.ones_like(a); s=c
    for j in range(13,0,-1):
        c=1-a*a*c/(2*j*(2*j-1))
        s=1-a*a*s/(2*j*(2*j+1))
    return c,s*a

def eval_pair(m,k,coeffs):
    x,s=angles(m,k)
    # Two powers of the transfer suffice because only even modes are needed.
    z=np.zeros_like(x); P=1+z; D=z
    nodes=np.arange(k//2,k*m,k)
    a,p,h=map(np.asarray,zip(*coeffs))
    F=np.zeros((2,len(x))); G=F.copy()
    M=np.zeros((2,m))
    K=P+p[:,0,None]-1; H=P+h[:,0,None]-1
    tail=np.cumsum(a[:,::-1],axis=1)[:,::-1]
    R=(p[:,None,0]*tail[None,:,0])[:,:,None]*P
    xx=x*x; ss=s*s; xs=x*s
    for j in range(1,m+1):
        v=(2*j-1)/(2*j); u=(2*j-2)/(2*j-1)
        b=xx-v*ss; c=(1+v)*xs; d=-u*c; e=u*(v*xx-ss)
        P,D=b*P+d*D,c*P+e*D
        F,G=b*F+d*G,c*F+e*G
        F+=a[:,j-1,None]
        M+=a[:,j-1,None]*(2*j*D[nodes])
        if j==m: break
        K+=p[:,j,None]*P
        H+=h[:,j,None]*P
        R+=p[:,None,j,None]*(F+tail[:,j,None])
    return M,H,K[:,None,:]*F-P*R

def one(m,k,t):
    D=cap(m)
    coeff,errs=data(m)
    ea,ek,eh=errs(D/t)
    assert max(ea,ek,eh)<1
    answer=np.full(3,1.e9)
    for j in range(t):
        l=coeff(D*j/t); r=coeff(D*(j+1)/t)
        a=max(np.sum(abs(l[0])),np.sum(abs(r[0])))
        b=max(np.sum(abs(l[1])),np.sum(abs(r[1])))
        assert b<10 and all(np.sum(abs(u[2]))<10 for u in (l,r))
        ep=2*(ek*(a+ea)+ea*b)
        M,H,U=eval_pair(m,k,[l,r])
        G=np.stack([U[0,0],(U[0,1]+U[1,0])/2,U[1,1]])
        # interpolation and sampling
        f=5/(k*k-5)
        ma=(np.min(M*(1-2*(np.arange(m)%2)))-2*m*ea)
        mh=np.min(H)-f*np.max(abs(H))-eh
        mg=np.min(G[:,k//2:])-f*np.max(abs(G))-ep
        answer=np.minimum(answer,[ma,mh,mg])
    return answer

def params(m):
    return (40,32) if m<5 else (24,12) if m<20 else (16,6) if m<50 else (12,2) if m<100 else (10,1)
if __name__=='__main__':
    L=np.full(3,1.e9)
    assert np.finfo(np.float64).nmant==52
    for m in range(2,400):
        u=one(m,*params(m))
        L=np.minimum(L,u)
        assert np.min(u)>.04,(m,u)
    print("PASS",L)
