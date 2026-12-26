"""Optional exact checks of exchange.md at three point pairs."""
from fractions import Fraction as F
def P(x,n):
    p=[F(1),x]
    for k in range(1,n):
        p.append(((2*k+1)*x*p[-1]-k*p[-2])/(k+1))
    return p
def test(m,x,y,d):
    C=lambda i:i*(2*i+1)
    B=lambda j:(2*j+1)*(j+1)
    z=C(m)+d
    def arrays(x):
        p=P(x,2*m)
        D=lambda k:sum((2*i+1)*p[i] for i in range(k%2,k+1,2))
        W=[1]+[p[2*i]+D(2*i-2)/(z-B(i-1)) for i in range(1,m+1)]
        A=[D(2*i-1)*z/(z-C(i)) for i in range(m+1)]
        H=[D(2*i)*z/(z-B(i)) for i in range(m)]
        return W,A,H
    X,U,A=arrays(x);Y,V,H=arrays(y)
    lhs=d*(z-1)/z**2*sum(x*(U[i]-U[i-1])*H[m-i]-y*(V[i]-V[i-1])*A[m-i]
                             for i in range(1,m+1))
    rhs=2*m*(X[m]-Y[m])
    g=lambda i:2*i*(z-B(i))/((4*i+1)*(z-C(i)))
    for j in range(1,(m+1)//2):
        i=m-j
        b=d*(z-1)*(4*i+1)*(4*j+1)*(g(j)-g(i))/((z-B(i))*(z-B(j)))
        assert b>0
        rhs-=b*(X[i]*Y[j]-X[j]*Y[i])
    assert lhs==rhs
for m in range(2,14):
    for x,y in [(F(0),F(1)),(F(3,5),F(4,5)),(F(8,9),F(-7,8))]:
        test(m,x,y,F(11,4))
print('PASS 36 exact checks')
