"""Exact rational checks for the vertical endpoint estimate. Requires Python 3 and SymPy."""
from sympy import Poly, symbols, fraction, cancel, Rational, expand

a,b=symbols('a b')
def positive(name,F):
    numerator,denominator=fraction(cancel(F))
    N=Poly(numerator,a,b)
    assert min(Poly(denominator,a,b).coeffs())>0
    assert min(N.coeffs())>0 and N.TC()>0
    print(name,len(N.terms()),min(N.coeffs()))

K=a+54
v=6/(1+b)
term=total=1
slope=0
for i in range(1,7):
    term=term*(-v)*(K-(i-1)*(i+2))/(K*i*(i+1))
    total+=term
    slope+=i*term/v
    if i==5:
        fifth,fifthSlope=total,slope
positive('negative slope',-slope)
positive('lower value',(fifth+Rational(3,20)).subs(b,0))
positive('upper value',-total.subs(b,0))
positive('lower slope',(fifthSlope+Rational(1,40)).subs(b,0))

i,j=a+1,b+1
m=i+j
M=(m+1)*(2*m+1)
N=M*(4*i+1)*(2*j+1)
D=i*j*(4*(m+i+1)**2-1)*(2*(m+j)+3)
positive('first correction',(D-m*N).subs(b,0))
positive('pole correction',(M-1)*(4*m+1)-4*m*m*(2*m-1))
P=28*m*N
Q=(20*m-11)*D
def S(x,y):
    return (-3542-1290*y+6402*x+2295*y**2-4486*x*y-345*x**2
            +120*y**3+2124*x*y**2+579*x**2*y-50*x**3)
def C(x,y): return (x+1)*(y+1)
F=4096*(Q-(m-1)*P)*(m-1)**2*C(a,j)*C(i,b)
F+=Q*(i*b*S(i,b)*C(a,j)-a*j*S(a,j)*C(i,b))
positive('even differences',expand(F))
