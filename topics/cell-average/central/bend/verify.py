"""Degree 148 and 149, t=999999937/1000000000. Integer interval verification."""
from fractions import Fraction as Rat
from pathlib import Path

N = 74
S = 1 << 384
GRID = 1 << 208
RADIUS = 1 << (384 - 168)


def require(test):
    if not test:
        raise ArithmeticError("certificate failed")


class Box:
    """The interval [lo/S,hi/S], with outward rounding."""
    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi
        require(lo <= hi)

    def __add__(self, y):
        if isinstance(y, int):
            return Box(self.lo + y*S, self.hi + y*S)
        return Box(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if isinstance(y, int):
            l, h = y*self.lo, y*self.hi
            return Box(min(l,h), max(l,h))
        p = (self.lo*y.lo, self.hi*y.lo, self.lo*y.hi, self.hi*y.hi)
        return Box(min(p)//S, -((-max(p))//S))

    __rmul__ = __mul__

    def __truediv__(self, y):
        if isinstance(y, int):
            require(y > 0)
            return Box(self.lo//y, -((-self.hi)//y))
        if y.hi < 0:
            return (-self)/(-y)
        require(y.lo > 0)
        return self * Box(S*S//y.hi, -((-S*S)//y.lo))

    def __rtruediv__(self, y):
        return Box(S*y,S*y)/self

    def widen(self):
        return Box(self.lo-RADIUS,self.hi+RADIUS)

    def size(self):
        return max(-self.lo,self.hi)


def c(i):
    return (i+1)*(i+2)//2


def level():
    # C_n < z < 2C_n. Certify signs, use no floating-point approximations.
    t = Rat(999999937,10**9)
    def test(x):
        z = Rat(x,S)
        return sum(t*z*(2*i+1)*c(N-i) /
                   ((z-c(i))*(z-c(i-2))*(z-t*c(N-i)))
                   for i in range(0,N+1,2)) - 1
    lo,hi = c(N)*S+1, 2*c(N)*S
    while lo+1<hi:
        mid=(lo+hi)//2
        if test(mid)>0:
            lo=mid
        else:
            hi=mid
    require(test(lo)>0>test(hi))
    return lo,hi


def params(z):
    a=1/z
    b=999999937*a/10**9
    d=a*0+1
    e=d/(2*N)
    w=[a*b*(2*i+1)/((1-a*c(i))*(1-a*c(i-2))*(1-b*c(N-i)))
       for i in range(0,N+1,2)]
    return a,b,e,w


def leg(x,h,full):
    # Three arrays of functionals applied to F_i and D_i.
    zero=x*0
    p=[zero+1,x]
    r=[zero,zero+1]
    for i in range(1,N+1):
        p.append(((2*i+1)*x*p[i]-i*p[i-1])/(i+1))
        if full:
            r.append(((2*i+1)*x*r[i]-i*r[i-1])/(i+1))
    v=[zero]+[i*(p[i-1]-x*p[i])/(1-x*x) for i in range(1,N+2)]
    def build(L):
        d=[]
        for i,l in enumerate(L):
            d.append((2*i+1)*l+(d[i-2] if i>=2 else zero))
        f=[(1-h*c(i))*l+h*d[i] for i,l in enumerate(L)]
        return f,d
    t=[r[i]-h*((1 if i%2 else x)-x*p[i])/(1-x*x)
       for i in range(N+2)] if full else []
    return build(p),build(v),build(t)


def moment(s,r,data,full=False):
    a,b,e,w=data
    (fx,_),(dx,_),(tx,_)=leg(s,a,full)
    (gy,dy),(ey,ddy),(ty,tdy)=leg(r,b,full)
    def Q(f,d):
        return sum(w[i//2]*f[i]*d[N-i] for i in range(0,N+1,2))
    def B(f,g):
        return f[0]*g[N+1]-(1-e)*f[N]*g[1]-e*f[N-2]*g[3]
    J=(Q(dx,dy),Q(fx,ddy),B(dx,gy),B(fx,ey))
    if not full:
        return Q(fx,dy),B(fx,gy),J
    # At a common zero, the integral of the two-variable determinant.
    h=5*(1-3*b)/2
    A=[1-b*c(i) for i in range(N+1)]
    C=[h*((1-3*b)/3 if i==0 else A[i])+(1-h+h*r*r)*A[i]
       for i in range(N+1)]
    W=(Q(tx,dy)*ty[N+1]-gy[N+1]*Q(tx,tdy)
       -(1-e)*(fx[N]*Q(tx,A)-tx[N]*Q(fx,A))
       -e*(fx[N-2]*Q(tx,C)-tx[N-2]*Q(fx,C))
       -B(tx,gy)*Q(fx,tdy)
       -a*b*s*(1-(1-e)*fx[N]-e*fx[N-2])/((1-s*s)*(1-r*r)))
    return J,W


def check(x,y,data):
    # Interval Newton. Uniform inverse bound over the whole box.
    s=Box(x,x)
    r=Box(y,y)
    p,g,_=moment(s,r,data)
    (l,h,k,o),W=moment(s.widen(),r.widen(),data,True)
    det=l*o-k*h
    # Every inverse maps the center residual into the open box.
    require(((o*p-h*g)/det).size()<RADIUS)
    require(((l*g-k*p)/det).size()<RADIUS)
    require((W*det).lo>0)
    return W/det


def main():
    data=params(Box(*level()))
    centers=[]
    for line in Path(__file__).with_name("centers.txt").read_text().splitlines():
        x,y=[int(v)*(S//GRID) for v in line.split()]
        require(RADIUS<x<S-RADIUS and (y==0 or RADIUS<y<S-RADIUS))
        centers.append((x,y))
    require(len(centers)==N//2*(N//2+1))
    require(sum(y==0 for x,y in centers)==N//2)
    require(all(abs(x-X)>2*RADIUS or abs(y-Y)>2*RADIUS
                for j,(x,y) in enumerate(centers) for X,Y in centers[:j]))
    weights=[check(x,y,data) for x,y in centers]
    require(min(w.lo for w in weights)*10**6>S)
    print("PASS 1406 disjoint boxes, 5550 nodes by reflection.")
    print("All weights exceed 1/1000000.")


if __name__ == "__main__":
    main()
