"""Symbolic identities for the even leading-form proof. Requires SymPy."""
from sympy import Poly, symbols, Rational as Q, cancel, fraction
i,j=symbols('i j')
m=i+j
C=lambda a:(a+1)*(2*a+1)
M=C(m)
def I(i,j):
    return (4*i+1)*M*C(j)/((M-C(i))*(M-C(i-1))*(M-C(j)))
D=cancel((1+Q(9,8)/(i*(i+1))+Q(9,8)/(j*(j+1))-Q(5,4)/m)/m-(I(i,j)+I(j,i))/2)
U=Q(51,20)*(i+Q(2,5))*(j+Q(2,5))/(m+Q(3,8))*((M-1)/((M-C(i))*(M-C(j))))**2
def positive(f,at,sub):
    for raw in fraction(cancel(f)):
        p=Poly(raw.subs(sub),i,j).shift_list(at)
        assert min(p.coeffs())>0 and p.coeff_monomial(1)>0
for g in [D,D**2-U]:
    positive(g,[2,2],{})
    positive(g,[0,1],{i:1})
print('PASS D>0 and D^2>U for all integer pairs i,j>=1 by symmetry and coefficient positivity')
# Demonstration only. The effective bend exceeds t/n here.
from fractions import Fraction as F
n=256
c=lambda l:(l+1)*(l+2)//2
z=c(n)+F(11,2)
assert sum((4*i+1)*z*c(n-2*i)/((z-c(2*i))*(z-c(2*i-2))*(z-c(n-2*i))) for i in range(n//2+1))>1
K=F((2*n+1)*(2*n-1),n*(n-1))
assert 3*n*F(11,2)/(2*K*(z-c(n-2)))>1
print('PASS example e>1/n for n=256, t=1')
