"""Check the projected exchange by exact moments away from the spectral root."""
from fractions import Fraction as F
from math import comb


def C(i):
    return i*(2*i+1)


def B(i):
    return (i+1)*(2*i+1)


def legendre(n):
    # Ordinary coefficients in the original variable.
    return {n-2*k: F((-1)**k*comb(n, k)*comb(2*n-2*k, n), 2**n)
            for k in range(n//2+1)}


def scale(k, p):
    return {i: k*a for i, a in p.items()}


def add(p, q):
    return {i: p.get(i, 0)+q.get(i, 0) for i in p.keys() | q.keys()}


def even(p):
    assert all(i % 2 == 0 for i in p)
    return {i//2: a for i, a in p.items()}


def product(p, q):
    ans = {}
    for i, a in p.items():
        for j, b in q.items():
            ans[i+j] = ans.get(i+j, 0)+a*b
    return ans


def at(p, point):
    return sum(a*point**i for i, a in p.items())


def moment(p, weight):
    return sum(a*(F(1, 2*i+1)-weight) for i, a in p.items())


class Transfer:
    def __init__(self, m, x, a, modified):
        self.V = x*x
        V, u2 = self.V, 1-self.V
        tau = (u2+F(2, m))/(4*m) if modified else F(0)
        self.tau = tau
        self.weight = a
        self.P = [even(legendre(2*i)) for i in range(m+1)]
        self.C = [{k: 2*k*p for k, p in poly.items()} for poly in self.P]
        self.W = [{0: F(1)}]
        for i in range(1, m+1):
            derivative = even({k-1: k*p for k, p in legendre(2*i-1).items()})
            self.W.append(add(self.P[i], scale(a/(1-a*B(i-1)), derivative)))
        self.w = [at(p, V) for p in self.W]
        self.c = [at(p, V) for p in self.C]
        self.f = at(self.P[m], V)-tau*self.c[m]

        # Obtain D_0 from the second solution, independently of the transfer.
        if x == 0:
            self.start = self.f*(a+1)-(1-tau)/self.f
        else:
            prev, now = F(0), F(-1)
            for n in range(1, 2*m):
                prev, now = now, ((2*n+1)*x*now-n*prev)/(n+1)
            T = 2*m*(x*now-prev)
            self.start = a*self.f-u2*now/x-tau*T

        self.D = [None]*(m+1)
        self.theta = [None]*(m+1)
        A, J = F(1), -2*m*tau
        for i in range(m, -1, -1):
            self.theta[i] = A
            self.D[i] = (a*A-(1-a*C(i))*J/max(1, 2*i))/(1-a*B(i-1))
            assert self.D[i] == self.apply(self.W[i])
            assert self.apply(self.C[i]) == A-(1-a*C(i))*self.f
            if i:
                p = F(2*i-1, 2*i)
                r = F(2*i-2, 2*i-1) if i > 1 else F(1)
                A, J = ((V-p*u2)*A+(1+p)*V*J,
                        r*((p*V-u2)*J-(1+p)*u2*A))
        assert self.apply(self.P[m]) == tau+a*self.f

    def apply(self, poly):
        d = {}
        for i, value in poly.items():
            for k in range(i):
                d[k] = d.get(k, 0)+value*self.V**(i-1-k)
        return (self.start*at(poly, self.V)
                - self.f*(1-self.V)*moment(d, self.weight))


def check(m, t, h, u, v, rev):
    z = C(m)+t*h
    a, b = 1/z, t/z
    gamma = h*(z-t)
    A, V = [F(0)]*(m+1), [F(0)]*(m+1)
    A[m] = F(1)
    for i in range(1, m):
        j = m-i
        A[i] = gamma*t*(4*j+1)/((z-C(i))*(z-t*B(j)))
        V[j] = gamma*t*(4*i+1)/((z-t*C(j))*(z-B(i)))
    gap = 1-t*C(m)/((z-t*C(m))*(z-1))-sum(
        V[j]*C(j)/(1-a*B(m-j-1)) for j in range(1, m))/gamma
    V[m] = gamma*(t*gap+t*z/((z-t*C(m))*(z-1)))/z
    L, K = F(0), gamma*(z-t*C(m))*gap/z
    if rev:
        a, b, A, V, L, K = b, a, V, A, K, L
    X, Y = Transfer(m, u, a, rev), Transfer(m, v, b, not rev)

    # The left and right polynomials in their natural product expansion.
    left = [scale(A[i], X.C[i]) for i in range(m+1)]
    left[m] = add(left[m], scale(L, X.P[m]))
    right = [scale(V[i], Y.C[i]) for i in range(m+1)]
    right[m] = add(right[m], scale(K, Y.P[m]))
    P = sum(at(left[i], X.V)*Y.w[m-i] for i in range(1, m+1))
    G = sum(at(right[i], Y.V)*X.w[m-i] for i in range(1, m+1))
    R = [2*i*A[i]-2*(m-i)*V[m-i] for i in range(m+1)]
    R[0] -= K
    R[m] += L
    d = -R[0]
    assert R[m] != 0

    # Verify the top-layer cancellation coefficient by coefficient.
    diff = {}
    for i in range(m+1):
        j = m-i
        for first, second in [(add(left[i], scale(-R[i], X.W[i])), Y.W[j]),
                              (X.W[i], scale(-1, right[j]))]:
            for k, c in first.items():
                for l, e in second.items():
                    diff[k, l] = diff.get((k, l), 0)+c*e
    assert not any(diff.values())

    # Direct monomial action on the full product contraction.
    direct = F(0)
    for i in range(1, m+1):
        for r in range(1, m+1):
            l, j = m-r, m-i
            bracket = X.apply(left[i])*X.w[l]-at(left[i], X.V)*X.apply(X.W[l])
            direct += bracket * Y.apply(product(Y.W[j], right[r]))

    # Raw projected exchange, including its endpoint correction.
    H = [V[i]*Y.theta[i] for i in range(m+1)]
    H[m] += K*Y.tau
    mixed = F(0)
    for i in range(1, m+1):
        j = m-i
        for l in range(i):
            r = m-l
            mixed += (X.D[i]*X.w[l]-X.w[i]*X.D[l])*(
                R[i]*Y.w[j]*H[r]-R[l]*V[j]*Y.c[j]*Y.D[r])
    end = sum(R[i]*(at(X.W[i], 1)-X.w[i])*at(Y.W[m-i], 1) for i in range(m+1))
    assert direct == mixed+gamma*a*b*X.f*Y.f*end

    # Corrected extension and the exact residual of each node substitution.
    top, base, change, Q, J, rest = R[m]*X.D[m], H[m], F(0), F(0), F(0), F(0)
    p0 = p1 = p2 = p3 = F(0)
    for i in range(1, m):
        j = m-i
        top += R[i]*X.D[i]*Y.w[j]
        base += H[j]*X.w[i]
        change += H[j]*(1-a*B(m-1))/(1-a*B(i-1))
        Q += X.D[i]*H[j]
        J += X.D[i]*(V[j]*Y.c[j]*Y.D[m]-H[j]*Y.w[m])
        rest += V[j]*(X.w[i]*(Y.c[j]*p0-Y.theta[j]*p1)
                      -X.D[i]*(Y.c[j]*p2-Y.theta[j]*p3))
        p0 += R[i]*X.D[i]*Y.D[j]
        p1 += R[i]*X.D[i]*Y.w[j]
        p2 += R[i]*X.w[i]*Y.D[j]
        p3 += R[i]*X.w[i]*Y.w[j]
    T = P-G
    assert T == R[m]*X.w[m]-d*Y.w[m]+p3
    corner = -d*gamma*a*b*X.D[0]*Y.f/((1-a)*(1-b*B(m-1)))
    rho = F(0) if rev else 1-X.V
    answer = top*(base-change*T/R[m])+corner+d*J+rest-rho*T*Q
    defect = T*(top*change/R[m]+(rho-1)*Q)-X.D[0]*(T*H[m]+d*G*Y.D[m])
    assert mixed == answer+defect


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = 0
    for m in range(2, 11):
        for t, x, y in [(F(0), F(1), F(0)), (F(1, 3), F(3, 4), F(2, 5)),
                        (F(9, 10), F(0), F(0)), (F(99, 100), F(5, 7), F(0)),
                        (F(1), F(1), F(1))]:
            for rev in [False, True]:
                check(m, t, 1+2*t, x, y, rev)
                count += 1
    x = Transfer(2, F(9, 10), F(1, 10), False)
    y = Transfer(2, F(1, 2), F(0), True)
    raw = 4*C(2)*y.tau*(x.D[2]-x.w[2]*x.D[0])
    assert raw == F(-1786041173, 2048000000)
    print(f"PASS raw projection obstruction {raw}")
    print(f"PASS {count} exact projected exchange tests")
