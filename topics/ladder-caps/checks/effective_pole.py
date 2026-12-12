"""Exact determinant, pole, residue and contour checks for the effective proof."""

from fractions import Fraction as F
from dataclasses import dataclass
from itertools import permutations


def det(matrix):
    order = len(matrix)
    result = 0
    for p in permutations(range(order)):
        value = (-1) ** sum(p[i] > p[j] for i in range(order) for j in range(i+1,order))
        for i in range(order):
            value *= matrix[i][p[i]]
        result += value
    return result


def mark_matrix(u, v):
    T = [
        [u,u,u*u,u],
        [-u,u,-u*u,-u],
        [2*u,0,3*u*u+u**3,2*u],
        [0,0,u**3,u*u],
    ]
    return [[(v if i == j else 0) - T[i][j] for j in range(4)] for i in range(4)]


def free_matrix(w, v):
    t = 1+w
    M = [
        [1,2,1,4],
        [t,1+t,1,2+2*t],
        [t*t,2*t,1,(1+t)**2],
        [t,2,0,4+t],
    ]
    return [[(v if i == j else 0) - M[i][j] for j in range(4)] for i in range(4)]


MARK_TERMS = {
    (0,4):1,
    (3,3):-1, (2,3):-4, (1,3):-2,
    (5,2):1, (4,2):3, (3,2):6, (2,2):2,
    (6,1):-2, (5,1):-4, (4,1):-4,
    (7,0):2, (6,0):2,
}


def partial(u, v, du=0, dv=0):
    result = 0
    for (i,j), coefficient in MARK_TERMS.items():
        if i < du or j < dv:
            continue
        for k in range(du):
            coefficient *= i-k
        for k in range(dv):
            coefficient *= j-k
        result += coefficient * u**(i-du) * v**(j-dv)
    return result


def free_den(w,v):
    return v*v*(v-1)*(v-8)-2*w*v**3-3*w*v*v+(8*w+2*w*w+w**3)*v-2*w**3


def free_num(w,v):
    return (2+w)*v**3+(-2+4*w)*v*v+(-6*w-2*w*w-w**3)*v+2*w**3


# Bidegree bounds are (12,4) for the marked determinant and (8,4) for the
# free determinant. For the bordered determinant, use bounds (10,4).
for u in range(13):
    for v in range(5):
        assert det(mark_matrix(u,v)) == partial(u,v)
        d1 = v-u*u
        d2 = v*v-2*u*v+2*u*u
        factored = (v-u**3-3*u*u)*d1*d2-2*u**3*(u+1)*d2+4*u**5
        assert factored == partial(u,v)
for w in range(11):
    t = 1+w
    for v in range(5):
        matrix = free_matrix(w,v)
        assert det(matrix) == free_den(w,v)
        col = [1,t,t*t,t]
        bordered = [row+[col[i]] for i,row in enumerate(matrix)]
        bordered.append([1,0,0,1,0])
        assert -det(bordered) == free_num(w,v)
        assert free_den(-2,v) == (v*v-4*v+8)*(v*v-v+2)
        assert 3*free_num(-2,v) == 2*v*(v*v-4*v+8)-2*(v+12)*(v*v-v+2)

v=23
r_lo,r_hi = F("2.0166"),F("2.0167")
assert partial(r_lo,v) > 0 > partial(r_hi,v)

R=F(5,2)
# Squared modulus of v-u^3-3u^2 expressed in x=cos(theta). Check the cubic
# identity at four points, then check positivity of the explicit quadratic.
def modulus_squared(x):
    return R**6+9*R**4+6*R**5*x - 2*v*(R**3*(4*x**3-3*x)+3*R**2*(2*x*x-1))+v*v


for x in (F(-1),F(-1,2),F(0),F(1)):
    diff = modulus_squared(x)-modulus_squared(1)
    assert diff == F(25,16)*(1-x)*(1840*x*x+2944*x+1189)
assert 2944**2-4*1840*1189 < 0
assert modulus_squared(1) == F(91,8)**2
den1=v-R*R
den2=v*v-2*v*R-2*R*R
assert den1 > 0 and den2 > 0
terms_upper = 2*R**3*(R+1)/den1 + 4*R**5/(den1*den2)
assert terms_upper < 7
assert (F(91,8)-7)*den1*den2 > 26000
assert 2**3+3*2**2 < v < R**3+3*R**2
assert v/R > R**2
assert v + 3*R**2 + R**3 < 58

delta = v**4-5*v**3+14*v**2-16*v+16
z = F(v*(v**3-5*v*v+4*v-4),delta)
A_mid = F(4*v*(v*v-2*v+2),delta)
W = [
    F(v*(v**3-7*v*v+8*v-8),delta),
    F(v**3*(3-v),delta),
    z,
    0,
]
assert 2*abs(z) + abs(A_mid) + R*abs(z) + abs(z) < 7
assert max(map(abs,W)) < 2
# Verify the two exterior resolvents at u=0 and 1, enough by affinity in u.
M23 = free_matrix(-2,v)
B=[1,0,0,1]
V=[1,-1,1,-1]
X=[[1,1,0,2],[-1,1,0,0],[1,0,0,1],[0,0,0,0]]


def mv(matrix, col):
    return [sum(a*b for a,b in zip(row,col)) for row in matrix]


def vm(row, matrix):
    return mv(list(zip(*matrix)), row)


def solve(matrix, col):
    d = det(matrix)
    result = []
    for j in range(len(col)):
        ij = [[(col[i] if k == j else x) for k,x in enumerate(row)] for i,row in enumerate(matrix)]
        result.append(F(det(ij),d))
    return result


assert [a+b for a,b in zip([1,-1,1,0],mv(X,solve(M23,V)))] == W
pre = solve(list(zip(*M23)),B)
for u in (0,1):
    Rmat = [[2,2,u,1],[-2,0,-u,-1],[2,-2,u,1],[-2,2,-u,-1]]
    A0=[2,0,u,1]
    assert [a+b for a,b in zip(A0,vm(pre,Rmat))] == [2*z,A_mid,u*z,z]


@dataclass(frozen=True)
class Interval:
    low: F
    high: F

    @classmethod
    def point(cls, value):
        return cls(F(value),F(value))

    def __add__(self, other):
        if not isinstance(other,Interval):
            other=Interval.point(other)
        return Interval(self.low+other.low,self.high+other.high)

    __radd__=__add__

    def __neg__(self):
        return Interval(-self.high,-self.low)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if not isinstance(other,Interval):
            other=Interval.point(other)
        products = (self.low*other.low,self.low*other.high,self.high*other.low,self.high*other.high)
        return Interval(min(products),max(products))

    __rmul__=__mul__

    def __truediv__(self, other):
        if not isinstance(other,Interval):
            other=Interval.point(other)
        assert other.low*other.high>0
        return self*Interval(1/other.high,1/other.low)

    def __pow__(self, exponent):
        result=Interval.point(1)
        for _ in range(exponent):
            result=result*self
        return result


r=Interval(r_lo,r_hi)
f_v=partial(r,v,dv=1)
assert f_v.low>0
slope=-partial(r,v,du=1)/f_v
assert slope.low>0
w=Interval.point(v)/r
Q=w*w-2*w+2
d=r*r/(w-r)
right=[(w-2)*(r+d)/Q,-w*(r+d)/Q,Interval.point(1),d]
l0=2*(w-1)/Q
l1=Interval.point(2)/Q
left=[l0,l1,Interval.point(1),(l0-l1+2)/(w-r)]
A=[2*z,A_mid, r*z,z]
a=sum(a*b for a,b in zip(A,right))
b=sum(a*b for a,b in zip(left,W))
normal=sum(a*b for a,b in zip(left,right))
K=a*b/(normal*r*slope)
pole=K/(r-1)
assert F(1,20)<pole.low<=pole.high<F(".053")
assert K.high/(R/r_hi-1)<1
assert 7*2*4*6*58**3/F(26000)+1<10000

# Free contour bounds used to control the analytic logarithmic error.
eps=F(1,10)
perturb=2*eps*3**3+3*eps*3**2+(8*eps+2*eps**2+eps**3)*3+2*eps**3
num_bound=(2+eps)*3**3+(2+4*eps)*3**2+(6*eps+2*eps**2+eps**3)*3+2*eps**3
assert perturb == F("10.565")
assert num_bound == F("80.165")
assert num_bound/(90-perturb)<2
assert 2*eps*10+3*eps+(8*eps+2*eps**2+eps**3)/6+2*eps**3/36<3
assert 8*3**106 < F(18,5)**107/4
assert F(33,4)/(8*F(5,4)**2) < F(".76")*F(".9")  # positive before multiplying
assert (F(33,4)/(8*F(5,4)**2)/F(".9"))**3*F("1.1")<F(".76")**3
assert 880*F(".76")**107<F(1,2)
assert 8*F(5,12)**107<F(1,2)

print("marked and free determinants, pole interval, residue and contour constants passed")
