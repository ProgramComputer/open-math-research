"""Rational spot checks for the odd anisotropic formulas.

No spectral root approximation enters. General rational z lets us check the
reproducing equations. A second step adjusts two coefficients to force a common
rational zero, so the divided-difference identity can be checked at that zero.
"""
from fractions import Fraction as F
from math import factorial


def leg(n):
    return [
        F((-1)**((n-i)//2)*factorial(n+i),
          2**n*factorial(i)*factorial((n-i)//2)*factorial((n+i)//2))
        if (n-i)%2 == 0 else F(0) for i in range(n+1)
    ]


def val(p, x):
    return sum(v*x**j for j,v in enumerate(p))


def scaled(p, c):
    return [c*a for a in p]


def add(p, q):
    n = max(len(p),len(q))
    return [a+b for a,b in zip(p+[0]*(n-len(p)),q+[0]*(n-len(q)))]


def deriv(p):
    return [i*p[i] for i in range(1,len(p))]


def mu(p, h, i=0):
    return sum(v*(F(1,j+i+1)-h) for j,v in enumerate(p) if (i+j)%2==0)


def rows(m, z, t, a, b):
    n = 2*m-1
    scale = 2*m*m
    M = m*(2*m+1)
    N = m*(2*m-1)
    P = [leg(i) for i in range(2*m+2)]
    poly = add(scaled(P[2*m], 1-b*(m+1)*(2*m+1)),
               scaled(deriv(P[2*m+1]), b))
    second = add(scaled(P[2*m],1-b*N), scaled(deriv(P[2*m-1]),b))
    third = add(scaled(P[2*m],1-b*M), [0]+scaled(deriv(P[2*m]),b))
    assert poly == second == third

    def coefficients(i,r,s):
        j = m-i
        B = (j+1)*(2*j+1)
        C = i*(2*i+1)
        prev = j*(2*j-1)
        rho = scale*t*(4*j+1)/((z-r*C)*(z-s*prev))
        return [rho*((l==j)+s*(4*l+1)/(z-s*B)) for l in range(j+1)]

    A = {(i,l):v for i in range(1,m+1)
         for l,v in enumerate(coefficients(i,F(1),t))}
    E = {(i,l):v for i in range(1,m+1)
         for l,v in enumerate(coefficients(i,t,F(1)))}
    c = {i:deriv(P[2*i]) for i in range(1,m+1)}
    e = {l:P[2*l] for l in range(m)}
    for C,xwt,ywt in [(A,a,b),(E,b,a)]:
        for i in range(1,n+1,2):
            for j in range(0,n-i+1,2):
                moment = sum(v*mu(c[k],xwt,i)*mu(e[l],ywt,j)
                             for (k,l),v in C.items())
                assert moment == scale*a*b
    lam = t*M/((z-M)*(z-t))
    lamp = 1-sum(v*val(c[k],1) for (k,l),v in E.items())/scale
    A = {i:v/lam for i,v in A.items()}
    E = {i:v/lamp for i,v in E.items()}
    assert A[m,0] == F(scale,M)
    return A,E,c,e,scaled(poly,scale)


def tensor_terms(terms):
    # A bivariate polynomial given by sum of v*p(X)*q(Y).
    out = {}
    for v,p,q in terms:
        for i,a in enumerate(p):
            if not a:
                continue
            for j,b in enumerate(q):
                if b:
                    out[i,j] = out.get((i,j),0)+v*a*b
    return out


def dx(p,x):
    out = {}
    for (i,j),a in p.items():
        for k in range(i):
            out[k,j] = out.get((k,j),0)+a*x**(i-1-k)
    return out


def dy(p,x,y):
    out = {}
    for (i,j),a in p.items():
        for k in range(j):
            out[0,k] = out.get((0,k),0)+a*x**i*y**(j-1-k)
    return out


def product(p,q,a,b):
    total = 0
    for (i,j),c in p.items():
        for (k,l),d in q.items():
            if (i+k)%2==0 and (j+l)%2==0:
                total += c*d*(F(1,(i+k+1)*(j+l+1))-a/(j+l+1)-b/(i+k+1))
    return total


def transfer(m,x):
    # An arbitrary value of the second solution at degree zero is allowed.
    Z = [F(-4,7)]
    Z.append(x*Z[0]-1)
    for n in range(1,2*m):
        Z.append(((2*n+1)*x*Z[n]-n*Z[n-1])/(n+1))
    T = [-1]+[n*(x*Z[n]-Z[n-1]) for n in range(1,2*m+1)]
    return Z,T


def check(m,x,y,t):
    M = m*(2*m+1)
    z = M+F(7,5)
    a,b = 1/z,t/z
    A,E,c,e,Fp = rows(m,z,t,a,b)

    def q(p,r):
        return sum(v*val(c[i],p)*val(e[j],r) for (i,j),v in A.items())

    def g(p,r):
        return val(Fp,r)+r*sum(v*val(c[k],r)*val(e[l],p)
                              for (k,l),v in E.items())

    # Changing these coefficients preserves all structural identities in (4).
    if x:
        A[m,0] -= q(x,y)/val(c[m],x)
    E[m,0] -= g(x,y)/(y*val(c[m],y))
    assert q(x,y)==0 and g(x,y)==0
    Q = tensor_terms((v,c[i],e[j]) for (i,j),v in A.items())
    G = tensor_terms([(v,e[l],[0]+c[k]) for (k,l),v in E.items()]
                     + [(1,[1],Fp)])
    u,v = 1-x*x,1-y*y
    direct = u*v*(product(dx(Q,x),dy(G,x,y),a,b)
                  -product(dx(G,x),dy(Q,x,y),a,b))

    X,S = transfer(m,x)
    Y,T = transfer(m,y)
    U = {i:S[2*i]+1-a*i*(2*i+1) for i in c}
    K = {l:-u*X[2*l]-x*a for l in e}
    D = {(k,j):(T[2*k]*val(e[j],y)+1 if j<=k else
                -v*val(c[k],y)*Y[2*j])-b*k*(2*k+1)
         for k in c for j in e}
    H = 2*m*m*(-(1-b*M)*v*Y[2*m]+b*y*T[2*m])
    answer = H*sum(w*U[i]*val(e[j],y) for (i,j),w in A.items())
    answer += y*sum(r*s*(U[i]*val(e[l],x)-val(c[i],x)*K[l])*D[k,j]
                    for (i,j),r in A.items() for (k,l),s in E.items())
    answer -= a*b*y*(q(1,1)*g(x,1)-x*g(1,1)*q(x,1))
    assert direct == answer


if __name__ == "__main__":
    assert __debug__
    for m in (1,2,3,4,6):
        for x,y,t in [(F(0),F(1,3),F(1,5)),(F(2,7),F(3,5),F(5,7)),
                      (F(5,6),F(14,15),F(49,50))]:
            check(m,x,y,t)
    print('PASS 15 rational row and determinant tests')
