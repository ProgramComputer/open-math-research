"""Exact polynomial checks for three.md and noncontact.md. Python 3.10+."""
from fractions import Fraction as Q


class Polynomial:
    def __init__(self, obj=0):
        if isinstance(obj, Polynomial):
            self.c = obj.c
        elif isinstance(obj, dict):
            self.c = {m: v for m, v in obj.items() if v}
        elif isinstance(obj, str):
            self.c = {(obj,): 1}
        else:
            self.c = {(): obj} if obj else {}

    def __add__(self, other):
        result = self.c.copy()
        for m, v in Polynomial(other).c.items():
            result[m] = result.get(m, 0) + v
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({m: -v for m, v in self.c.items()})

    def __sub__(self, other):
        return self + -Polynomial(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        result = {}
        for m, v in self.c.items():
            for n, w in Polynomial(other).c.items():
                k = tuple(sorted(m + n))
                result[k] = result.get(k, 0) + v * w
        return Polynomial(result)

    __rmul__ = __mul__

    def square(self):
        return self * self

    def derivative(self, x):
        name, = next(iter(x.c))
        result = {}
        for m, v in self.c.items():
            if name in m:
                n = list(m)
                n.remove(name)
                result[tuple(n)] = v * m.count(name)
        return Polynomial(result)

    def check(self, other):
        diff = (self - other).c
        assert not diff, diff


def variables(names):
    return map(Polynomial, names.split())


def check_initial():
    # C is the only other label on arcs incident with A. Model arbitrary
    # later flow by its total gradient difference on the later sites.
    A, C, X, p, D, R, alpha, rho, W, Z0 = variables("A C X p D R alpha rho W Z0")
    lam = alpha + rho
    delta = A - C
    w0 = W + alpha * delta
    Y, Z = X - R * A, Z0 - p * A
    var = (-lam * Y + rho * Z) * delta + p * A * W
    var.derivative(A).check(-lam * Y + rho * Z + (lam*R-rho*p)*delta + p*W)
    obj = var - Q(1,2) * D * w0.square()
    obj.derivative(A).derivative(A).check(2*(lam*R-rho*p)-D*alpha.square())
    diag = 2*(lam*R-rho*p)-D*alpha.square()
    # Replace pR A*delta/|delta|^2 by D lambda (p-R) from stationarity.
    (-D*diag).check((D*alpha-p).square()+p*(2*R-p)+2*D*lam*(p-R)-2*p*R)


def check_strict():
    A, C, k, D, alpha, p, q, T = variables("A C k D alpha p q T")
    R, Rp, Lr, Lw, Ls, l, r, w, s = variables("R Rp Lr Lw Ls l r w s")
    u, v = alpha + r + s - l, l + w - r
    Y = -R*A
    Z = lambda c: -p*A - c*C
    W = lambda c: Z(q) - c*k
    obj = (-Q(1,2)*k.square()-k*W(T+1)
           +(l*(C-A)+u*(k-A))*Y+r*(A-C)*Z(Lr)+v*(k-C)*Z(Rp)
           +s*(A-k)*W(Ls)+w*(C-k)*W(Lw)
           -Q(1,2)*D*(alpha*A+(1-alpha)*k).square())
    row = obj.derivative(C)
    row.derivative(A).check(l*(p-R)-r*Lr-s*q)
    row.derivative(C).check(2*(r*Lr+v*Rp-w*q))
    row.derivative(k).check(q*(1+w+s)-v*Rp-w*Lw)


def check_alternating():
    L, d, k, D, alpha, r, m, T, rho, t = variables("L d k D alpha r m T rho t")
    beta = 1-alpha
    R = r+2*m
    A, C = L+d, L-d
    Y = -R*L - r*d
    Z = Y-t*A-k
    # Internal signed mass is 2*rho*d and the remaining L moment is free.
    J = Polynomial("J")
    obj = (-Q(1,2)*k.square()-k*(Z-T*k)+(alpha+rho)*(k-A)*Y
           +rho*(C-k)*Z-2*r*rho*d.square()+J*L*d
           -Q(1,2)*D*(alpha*A+beta*k).square())
    H = lambda x,y: obj.derivative(x).derivative(y)
    H(L,L).check(2*R*alpha - 2*t*rho - D*alpha.square())
    H(d,d).check(2*r*alpha + 2*t*rho - D*alpha.square())
    H(L,k).check(beta*(R-D*alpha)+t*(1+rho)-rho)
    H(d,k).check(beta*(r-D*alpha)+t*(1+rho)+rho)
    H(k,k).check(1+2*T+2*rho-D*beta.square())


def check_reduction():
    x, y, s, P, t, Q0, m, C0, X, r = variables("xi eta s P t Q m C0 X r")
    R = r+2*m
    f = [x.square()*Q0-2*R*s+2*t*P+s*X,
         y.square()*Q0-2*r*s-2*t*P+s*X,
         -x*Q0-R+X-C0+P,
         -y*Q0-r+X-C0-P]
    ((s+x).square()*Q0-(s+y).square()*Q0-4*P*(s-t)).check(
        f[0]-f[1]-2*s*(f[2]-f[3]))
    ((t+x).square()*Q0-(t+y).square()*Q0-4*m*(s-t)).check(
        f[0]-f[1]-2*t*(f[2]-f[3]))
    (2*s*(s*Q0+X)-4*C0*s-Q0*((s+x).square()+(s+y).square())).check(
        -f[0]-f[1]+2*s*(f[2]+f[3]))


if __name__ == '__main__':
    check_initial()
    check_strict()
    check_alternating()
    check_reduction()
    print("PASS. Initial, strict, alternating and reduced polynomial identities.")
