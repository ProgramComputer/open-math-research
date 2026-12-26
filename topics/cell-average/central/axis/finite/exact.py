from fractions import Fraction as F
from itertools import product

def check(m,x,y,d):
    C=lambda i:i*(2*i+1)
    B=lambda j:(2*j+1)*(j+1)
    z=C(m)+d;ga=d*(z-1)/z**2
    h=[(4*i+1)*z/(z-B(i)) for i in range(m+1)]
    g=[2*i*(z-B(i))/((4*i+1)*(z-C(i))) for i in range(m+1)]
    a=[ga*z*h[m-i]/(z-C(i)) for i in range(m+1)]
    R=[ga*h[i]*h[m-i]*(g[i]-g[m-i]) for i in range(m+1)]
    M=[[ga*h[i]*h[j]*(1 if i+j<m else g[i] if i+j==m else 0) for j in range(m+1)] for i in range(m+1)]
    span=range(m+1)
    def data(x):
        p=[F(1),x]
        Z=[2*x,2*x*x-1]
        for n in range(1,2*m):
            for t in [p,Z]:
                t.append(((2*n+1)*x*t[-1]-n*t[-2])/(n+1))
        D=lambda k:sum((2*i+1)*p[i] for i in range(k%2,k+1,2))
        W=[1]+[p[2*i]+D(2*i-2)/(z-B(i-1)) for i in range(1,m+1)]
        T=[-F(1)]+[2*i*(x*Z[2*i]-Z[2*i-1]) for i in range(1,m+1)]
        L=[(x*T[i]-(z-C(i))*(1-x*x)*Z[2*i])/(z-B(i-1)) for i in span]
        c=[D(2*i-1) for i in span]
        for i in span:
            assert sum(h[l]*(L[i]*W[l]-L[l]*W[i]) for l in range(i))==x*(z/(z-B(i-1))-W[i])
            assert sum(M[j][i]*W[j] for j in span)==x*a[m-i]*c[m-i]
        return W,T,L,c
    X,U,K,b=data(x)
    W,T,L,c=data(y)
    E=[z/(z-B(i-1)) for i in span]
    assert all(W[i]*T[i]-c[i]*L[i]==-(z-C(i))/(z-B(i-1)) for i in span)
    terms=F(0)
    for i in span:
        for l in range(i):
            j=m-i;r=m-l
            c1=sum((M[i][s]*M[k][l]-M[l][s]*M[k][i])*L[max(s,k)]*W[min(s,k)] for s,k in product(span,span))
            c2=y*(R[i]*a[r]*W[j]*T[r]-R[l]*a[j]*c[j]*L[r])
            assert c1==c2+y*ga*R[i]*h[l]*E[j]
            terms+=(c1-c2)*(K[i]*X[l]-K[l]*X[i])
    q1x=sum(a[i]*C(i)*X[m-i] for i in span)
    qx1=sum(a[i]*b[i]*E[m-i] for i in span)
    assert terms==x*y*ga*(q1x-x*qx1)
if __name__=='__main__':
    for m in range(2,11):
        for x,y in [(F(0),F(1)),(F(3,5),F(4,5)),(F(8,9),F(7,8))]:
            check(m,x,y,F(11,4))
    print('PASS 27 exact contraction checks')
