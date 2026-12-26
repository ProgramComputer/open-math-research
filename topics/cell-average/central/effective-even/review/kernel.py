"""Reconstruct the two axis equations without the endpoint kernel expansion."""
from math import comb
from sympy import Matrix, Poly, Rational as Q, cancel, diff, expand, legendre, symbols

x, u = symbols('x u')

def C(j):
    return (2*j+1)*(j+1)

def ell(j):
    return Q((2*j+1)*comb(2*j,j),4**j)

def D(j):
    return diff(legendre(2*j+1,x),x)

def F(j,h):
    return (1-h*Q((j+1)*(j+2),2))*legendre(j,x)+h*diff(legendre(j+1,x),x)

def moment(h,k):
    return 0 if k%2 else Q(1,k+1)-h

def average(f,h):
    return sum(a*moment(h,k) for (k,),a in Poly(f,x).terms())

def divided(f,h):
    f = Poly(f,x)
    return sum(a*sum(moment(h,k-i-1)*x**i for i in range(k))
               for (k,),a in f.terms())

def equal(f,g):
    assert expand(f-g) == 0

def case(m,z,t):
    n = 2*m
    a,b,two = 1/z,t/z,Q(2)
    delta,d = z-C(m),z-t*C(m)
    rho = delta*(z-t)/(d*(z-1))
    xi = (-1)**m*ell(m)
    e = (3*delta*(z-t)*(1+a)*n*(n-1)/
         (two*(1-6*b)*(z-1)*(2*n+1)*(2*n-1)*(z-C(m-1))))

    # Solve the reproducing equations directly in the even-even monomial
    # basis at an arbitrary rational level z > C(m), before imposing q(1,1)=1.
    ids = [(2*i,2*j) for i in range(m+1) for j in range(m+1-i)]
    G = Matrix([[moment(a,i+k)*moment(b,j+l) for k,l in ids] for i,j in ids])
    coeff = G.inv()*Matrix([a*b]*len(ids))
    scale = delta*(z-t)/(t*xi)
    q = sum(c*x**i*u**j for c,(i,j) in zip(coeff,ids))
    sec = sum(t*z*(4*j+1)*C(m-j)/((z-C(j))*(z-C(j-1))*(z-t*C(m-j)))
              for j in range(m+1))
    equal(q.subs({x:1,u:1}),sec)
    Qx = scale*q.subs(u,0)
    Uy = scale*q.subs(x,0).subs(u,x)

    # Horizontal finite coefficients and the correction to T, modulo Q(x).
    H = (-1)**m*D(m)/ell(m)
    for j in range(m):
        i = m-j
        pref = delta*(z-t)/(ell(m)*(z-C(j)))
        H += (-1)**j*pref*(ell(i)/(z-t*C(i))+ell(i-1)/(z-t*C(i-1)))*D(j)
    equal(Qx,H)
    G3 = average(cancel(F(3,b)/x),b)
    GN = average(cancel(F(n+1,b)/x),b)
    J = F(n-2,a)
    correction = -e*G3/GN*(divided(H*J,a)-H*divided(J,a))
    equal(correction,rho*(1+a)*x)
    # Direct moments vs. the three-term recurrence used in the horizontal code.
    H0,H1 = 0,1
    for k in range(1,n+1):
        equal(H1,divided(legendre(k,x),0))
        H0,H1=H1,expand(((2*k+1)*x*H1-k*H0)/(k+1))

    # Vertical identities, including elimination before setting B=0.
    B = F(n+1,b)-(1-e)*x*F(n,a).subs(x,0)-e*F(3,b)*J.subs(x,0)
    f = ((1-e)*(1+delta/(n+1))-
         e*(1-5*(1-3*b)*(1-x*x)/2)*ell(m-1)/ell(m)*(1+(z-C(m-1))/(n-1)))
    equal(z*B/xi,t*x*D(m)/xi+d*legendre(n+1,x)/xi-x*f)
    direct = 1+delta*ell(m-1)/(ell(m)*(z-C(m-1)))
    reduced = 1
    beta = prefix = 0
    for j in range(1,m+1):
        i = m-j
        c = delta*(z-t)/(ell(m)*(z-t*C(j)))
        direct += (-1)**j*c*(ell(i)/(z-C(i))+(ell(i-1)/(z-C(i-1)) if i else 0))*D(j)
        H = delta*(z-t)*(4*j+1)*ell(i)/(ell(m)*(z-C(i))*(z-t*C(j-1)))
        reduced += ((-1)**j*H-(4*j+1)*prefix)*legendre(2*j,x)
        prefix += (-1)**j*t*H/(z-t*C(j))
        beta += (-1)**(m-j)*ell(m)*H/(z-t*C(j))
    equal(Uy,direct)
    equal(x*Uy,x*(reduced+beta*f)-beta*d*legendre(n+1,x)/xi+beta*z*B/xi)

i,j,h = symbols('i j h')
M = C(i+j)
A = (2*(i+j)+2*i+3)*(2*(i+j)+2*j+1)
A1 = (2*(i+j)+2*i+1)*(2*(i+j)+2*j+3)
equal(2*(i+1)*A-(2*i+1)*A1,28*i*j+6*i+8*j*j+18*j+3)
equal(4*(M-C(i))*(M-C(j-1)),4*j*(i+1)*A)
assert cancel(1-Q(2)*j*(h-C(j))/((2*j+1)*(h-C(j-1)))
              -1/(2*j+1)-(4*j-1+1/(2*j+1))/(h-C(j-1))) == 0
for m in range(2,7):
    for delta,t in [(Q(2),Q(1)), (Q(4,3),Q(1,2)), (Q(3,8),Q(2,7)), (Q(29,5),Q(999,1000))]:
        case(m,C(m)+delta,t)
print("20 rational product-moment reconstructions pass, n=4,6,8,10,12.")
