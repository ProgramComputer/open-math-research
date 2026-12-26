"""Fixed polynomial checks for the first extension layer. Python 3 with SymPy."""
from sympy import Poly, Rational, symbols

x,y,u = symbols('x y u')
x,y,u = (Poly(a,x,y,u) for a in (x,y,u))
def positive(A):
    assert A.TC()>0 and min(A.coeffs())>0
    return len(A.terms())

def spectral():
    i,j=x+1,y+1
    m=i+j
    p,q=31,10
    Z=m*(2*m+1)*q+p
    D=p*((4*m-1)*q+p)*(Z-q)
    E=D-(4*m-1)*Z*q*q
    positive(E)
    P=D*(4*i-1)*Z*(j+1)*(2*j+1)*q**2
    Q=E*(Z-q*i*(2*i+1))*(Z-q*(i-1)*(2*i-1))*(Z-q*(j+1)*(2*j+1))
    def C(a,b):
        return (2*a+2)*(2*b+3)
    def S(a,b):
        return (3691 -608464*b+559272*a -151951*b*b+41687*a*b+56927*a*a
                +65159*b**3+37816*a*b*b+43375*a*a*b-9410*a**3
                +253*b**4+22119*a*b**3+25027*a*a*b*b+7016*a**3*b-214*a**4)
    R=10000*(Q-(m-1)*P)*(m-1)**3*C(x,j)*C(i,y)
    R+=Q*(i*y*S(i,y)*C(x,j)-x*j*S(x,j)*C(i,y))
    return positive(R*m**20)

def folding(v,k):
    m=v+k
    n=2*m-1
    a,b=v,n-v
    E=31+10*u
    F=10+10*u
    z=m*(2*m+1)*F+E
    def H(i):
        return z-(i+1)*(i+2)*F*Rational(1,2)
    def T(i):
        return (2*i+1)**2*H(i-1)*4
    def R(i):
        return (2*i+2)*(4*i+1)*H(i)
    g0=(2*n+1)*H(1)*H(n-1)
    dg=g0-3*n*H(0)*H(n)
    df=(2*a+2)*(2*b+1)*H(a+1)*H(b-1)
    nf=df-(2*a+3)*2*b*H(a)*H(b)
    dv=(2*a+3)*(2*b+2)*H(a)*H(b-2)
    nv=dv-(2*a+4)*(2*b+1)*H(a-1)*H(b-1)
    for w in (dg,nf,nv):
        positive(w)
    A=m*4*(n+1)*(64*n+17)*H(0)*H(n)*g0*T(a)*T(b)*nf*dv*50
    B=64*(2*n+1)**2*z*H(n-1)*dg*R(a)*R(b)*df*nv*157
    L=z*z*H(n-1)**2*157*4*(8*v+9)*(4*n-8*v+1)
    M=4*H(2*v)**2*H(n-2*v-2)**2*50*(64*n+81)
    C=10000*L+48**2*M
    D=C-96*100*L
    P=(6*v*k+5*k-5*v)*(m+5)-v*k
    Q=3*v*k*(m+5)
    return B*P*C-A*Q*D

print('PASS spectral bound',spectral())
Z=folding(1+x,2+y)
assert all(k==0 or c>0 for (i,j,k),c in Z.terms())
print('PASS positive-degree terms in the shift parameter')
z0=Z.eval(2,0)
for a,b in [(x+y,y),(x+y,2*x+y),(x,2*x+y)]:
    A=sum((a**i)*(b**j)*int(c) for (i,j),c in z0.terms())
    assert all(c.is_Integer for c in z0.coeffs())
    print('PASS region',positive(A))
