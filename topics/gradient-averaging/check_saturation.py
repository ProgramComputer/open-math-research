"""Proposed saturation certificate for the prefix (3/2, 7/4, 3/4).
Check with Python 3.13 and SymPy 1.14, assertions enabled.
"""
import sympy as sp
from sympy import Matrix, Rational as R

if not __debug__:
    raise RuntimeError("Enable assertions.")

s = sp.symbols("s")
cubic = 61479*s**3 - 167400*s**2 - 1254400
lo, hi = R(3998848, 10**6), R(3998849, 10**6)
assert cubic.subs(s, lo) < 0 < cubic.subs(s, hi)


def bounds(poly):
    """Enclose a polynomial on the positive interval [lo,hi]."""
    a = b = 0
    for (k,), c in sp.Poly(poly, s, domain="QQ").terms():
        a += min(c*lo**k, c*hi**k)
        b += max(c*lo**k, c*hi**k)
    return a, b


def positive(r):
    n, d = sp.fraction(sp.cancel(r))
    a, b = bounds(n)
    c, f = bounds(d)
    assert (a > 0 and c > 0) or (b < 0 and f < 0), r


def zero(r):
    n, d = sp.fraction(sp.cancel(r))
    a, b = bounds(d)
    assert a > 0 or b < 0
    assert sp.rem(n, cubic, s, domain="QQ") == 0, r


# Constants and the nonzero finite-site flow coefficients.
r = 28/(9*s)
e = 11*s/10 - R(8, 9) - 784/(81*s)
z = R(4, 3) - 23*s/80
t, m = e*z, z/e
for expr in [e, r, z, t, 1-t, m]:
    positive(expr)
A = R(9, 2)-2*m
B = (8*m*r + 5*A-21)/3
C = (16*A-10*B-60)/3
J = (9-3*A+3*B-C)/8
D = A-B+R(7, 2)-8*r*J/3
E = (8*A+35)/5-B-D
F = 10+10*E/3-C
G = 2*z*r-A+B+E+D-R(7, 2)
H = 2*J*e-E+C+F-R(3, 2)
K = 3*E/4+C/4+F/4+R(9, 16)
flow = Matrix([[0,A,0,0],[B,0,E,D],[C,0,0,F],[0,G,H,0]])
w = ((flow-flow.T)*sp.ones(4, 1))[:3, 0]/2
for expr in [A,B,C,D,E,F,G,H,*w,5-sum(w),m*K-J**2]:
    positive(expr)

# Expand directly in a single coordinate and arbitrary slack values v_i.
d0,d1,d2,y,g = sp.symbols("d0 d1 d2 y g")
v = sp.symbols("v0:4")
delta = [d0,d1,d2,0]
grad = [g+d for d in delta]
h = [R(3,2),R(7,4),R(3,4)]
x = [0,0,0,g+y]
for i in range(2, -1, -1):
    x[i] = x[i+1]+h[i]*grad[i]
Y = [x[i]-grad[i] for i in range(4)]
I = Matrix(4,4,lambda i,j:(grad[i]-grad[j])*Y[i]-v[i]+v[j])
W = x[0]**2-(1-t)*y**2-25*g**2-10*(g*y-v[3])
V = d0+r*d1+e*y
slack = sum(flow.multiply_elementwise(I))
slack += 2*sum(w[i]*v[i] for i in range(3))+2*(5-sum(w))*v[3]
res = W-slack-m*V**2-2*J*V*d2-K*d2**2
for coeff in sp.Poly(res, d0,d1,d2,y,g,*v).coeffs():
    zero(coeff)

# A matching relaxed example in the orthogonal basis (y,d1).
metric = sp.diag(1, s*e)
def dot(u,v):
    return (u.T*metric*v)[0]
y,d1 = Matrix([1,0]),Matrix([0,1])
g = -R(2,5)*y-R(3,10)*d1
grad = [g-r*d1-e*y,g+d1,g,g]
x = [0,0,0,g+y]
for i in range(2, -1, -1):
    x[i] = x[i+1]+h[i]*grad[i]
Y = [x[i]-grad[i] for i in range(4)]
slacks = Matrix(4,4,lambda i,j:dot(grad[i]-grad[j],Y[i]))
a, b = (99*s-280)/180, 9*s/40
positive(a)
positive(b)
for err in slacks - e*Matrix([[0,0,a,a],[0,0,0,0],[0,b,0,0],[1,0,0,0]]):
    zero(err)
zero(dot(x[0],x[0])-(1-t)-25*dot(g,g)-10*dot(g,y))
print("PASS. Positive flow, quadratic identity and matching relaxed equality.")
