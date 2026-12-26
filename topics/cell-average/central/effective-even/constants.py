"""Rational and symbolic checks for several estimates in horizontal.md."""
from fractions import Fraction as Q
from sympy import symbols, Poly, cancel

j, i, d, r, n = symbols("j i d r n")
C = lambda j:(j+1)*(2*j+1)
for p in range(2):
    D = lambda i0:C(i+j+p) + d-C(i0)
    delta=(2*j+2)*(2*i+1)*D(j+1)*D(i-1)-(2*j+3)*2*i*D(j)*D(i)
    poly=Poly(cancel(delta/(i-j-1)).subs(i,j+1+r),j,r)
    print("Monotonicity quotient at shift",p, poly)
    for powers,f in poly.terms():
        assert Poly(f,d).nth(2)<=0
        assert Poly(f,d).degree()<=2
        b=min(f.subs(d,0), f.subs(d,6))
        if p and powers==(0,0):assert b>=-30
        else:assert b>=0
        if p and powers==(1,0):assert b>=428
        if p and powers==(0,1):assert b>=214

L=lambda t:1-2/(5*(t+Q(1,2))**2)
ratio=(n+1)*(n+3)*(2*n+1)/(n*(n+2)*(2*n+5))
assert cancel(L(n+2)-L(n)*ratio-(4*n**2 + 12*n + 45)/(5*n*(n + 2)*(2*n + 1)*(2*n + 5)**2))==0
A=lambda j:(2*j+1)*(2*j+3)/((4*j+3)*(4*j+5))
B=lambda j:4*j*(j+1)/((4*j+3)*(4*j+1))
assert cancel(B(j)-A(j-1)-3/((4*j-1)*(4*j+1)*(4*j+3)))==0
for f in [lambda j:1,C]:
    x=A(j)*(f(j)+(2*j+2)*f(j+1)/(2*j+3))+B(j)*(f(j)+(2*j+1)*f(j-1)/(2*j))
    assert cancel(x-f(j))==0
print("Wave and recurrence identities pass")
g = 1/(2*j+1) + (4*j-1+1/(2*j+1))/(d-C(j-1))
assert cancel(g-1+2*j*(d-C(j))/((2*j+1)*(d-C(j-1))))==0
print("Lower-sum coefficient comparison passes")
