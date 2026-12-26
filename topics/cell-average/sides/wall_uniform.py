"""Exact coefficient check in wall_uniform.md. Uses Python 3 and SymPy."""
from sympy import Poly,symbols
u,v=symbols('u v')
u,v=(Poly(s,u,v) for s in (u,v))
i,j=u+1,v+1
m=i+j
P=4*(4*i-1)*(2*j+1)*m*(2*m+1)
Q=3*(2*i-1)*j*(4*(m+i)**2-1)*(2*m-i+1)
def S(a,b):
    return 9-16*b+24*a+38*b*b+7*a*b+a*a+b**3+16*a*b*b+6*a*a*b-a**3
def C(a,b):
    return (a+1)*(b+1)
R=32*(Q-(m-1)*P)*(m-1)**2*C(u,j)*C(i,v)
R+=Q*(i*v*S(i,v)*C(u,j)-u*j*S(u,j)*C(i,v))
R*= (m-1)**2
assert R.TC()>0 and min(R.coeffs())>0
print("PASS",len(R.terms()),"positive coefficients, minimum",min(R.coeffs()))
