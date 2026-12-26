"""Exact checks on the kernel, both restrictions, and the weight identity.

We test algebra at arbitrary z > M. To reproduce the annihilator identity,
replace the corner mass ab by the reciprocal of the reproducer at (1,1).
It equals ab at the secular root. This routine does not prove the estimates.
"""
from sympy import Poly, QQ, Rational as rat, binomial, diff, legendre, symbols

x, y, s = symbols("x y s")


def p(k, X):
    return legendre(k, X)


def c(k):
    return (k+1)*(k+2)//2


def d(k, X):
    return diff(p(k+1, X), X)


def f(k, h, X):
    return (1-h*c(k))*p(k, X) + h*d(k, X)


def ds(g, X, value):
    return Poly(g - g.subs(X, value), x, y, s, domain=QQ).exquo(
        Poly(X-value, x, y, s, domain=QQ)).as_expr()


def xi(j):
    return (-1)**j*(2*j+1)*binomial(2*j, j)/4**j


def ck(n, t):
    m = n//2
    z = c(n)+rat(3, 2)
    a, b = 1/z, t/z
    delta, gap = z-c(n), z-t*c(n)
    rho = delta*(z-t)/((z-1)*gap)
    # Independent expansion into the full orthogonal product basis.
    R = sum((2*i+1)*(2*j+1)*f(i, a, x)*f(j, b, y)
            / ((1-a*c(i))*(1-a*c(i-2))*(1-b*c(j))*(1-b*c(j-2)))
            for i in range(0, n+1, 2) for j in range(0, n+1-i, 2))
    mass = 1/R.subs({x:1, y:1})
    Q = (R*delta*(z-t)/(z*z*xi(m))).expand()
    h = sum(delta*(z-t)/abs(xi(m))*abs(xi(i)*xi(j))
            / ((z-c(2*j))*(z-t*c(2*i)))*d(2*j,x)/xi(j)
            for j in range(m+1) for i in [m-j, m-j-1] if i >= 0)
    v = sum(delta*(z-t)/xi(m)*xi(j)*d(2*i,y)
            / ((z-c(2*j))*(z-t*c(2*i)))*sign
            for i in range(m+1)
            for j, sign in [(m-i,1),(m-i-1,-1)] if j >= 0)
    assert (Q.subs(y,0)-h).expand()==0
    assert (Q.subs(x,0)-v).expand()==0
    assert (sum(h.expand().coeff(x, j)*(rat(1,j+1)-a)
                for j in range(0,n+1,2))-rho*(1-a))==0
    q0 = Poly(h.subs(x,s),s,domain=QQ)
    Ts = sum(coef*(rat(1,i+1)-a)*s**k for (i,k),coef in
             Poly(ds(h,x,s),x,s).terms() if i%2==0)
    for e in set([rat(0), t/(2*n), rat(1,2*n)]):
        B = (f(n+1,b,y)-(1-e)*y*f(n,a,x)-e*f(n-2,a,x)*f(3,b,y)).expand()
        J = (ds(Q,x,s)*ds(B.subs(x,s),y,0)
             -ds(B,x,s)*ds(Q.subs(x,s),y,0))
        W = sum(coef*((rat(1,i+1)-a)*(rat(1,j+1)-b)-mass)*s**k
                for (i,j,k),coef in Poly(J,x,y,s).terms() if i%2==j%2==0)
        kappa = 2*e*(1-6*b)*z/(3*gap)*rat((2*n+1)*(2*n-1),n*(n-1))*(1-a*c(n-2))
        err = W - gap/z/xi(m)*(Ts+kappa*s)
        assert Poly(err,s,domain=QQ).rem(q0).is_zero
    return len(set([rat(0), t/(2*n), rat(1,2*n)]))


if __name__=="__main__":
    count=sum(ck(n,t) for n in range(4,13,2) for t in [rat(1,4),rat(5,6),rat(1)])
    print("PASS 15 kernel tests and",count,"direct determinant tests")
