"""Exact spot checks of both tilted columns and the endpoint grouping."""
from fractions import Fraction as F
from math import comb


def C(i):
    return i*(2*i+1)


def B(i):
    return (i+1)*(2*i+1)


def rodrigues(k, x):
    p = d = F(0)
    for j in range(k//2+1):
        c = F((-1)**j * comb(k, j)*comb(2*k-2*j, k), 2**k)
        r = k-2*j
        p += c*x**r
        if r:
            d += c*r*x**(r-1)
    return p, d


class Axis:
    """Use the squared-variable odd recurrence independently of the one-step states."""

    def __init__(self, N, x, u, w, z):
        m = N//2
        assert x*x+u*u == 1
        gap = z/w-C(m)
        kappa = gap*u/(N*x)
        self.nu2 = 1+kappa*kappa
        self.scale = w*self.nu2
        self.tau = gap*u*u/(N*N*x*x)
        v = [rodrigues(2*i, x) for i in range(m+1)]
        self.p = [p for p, _ in v]
        self.S = [x*d for _, d in v]
        self.f = self.p[m]-self.tau*self.S[m]
        self.W = [F(1)]+[self.p[i]+w*rodrigues(2*i-1, x)[1]/(z-w*B(i-1))
                         for i in range(1, m+1)]
        self.D = [None]*(m+1)
        self.theta = [None]*(m+1)
        theta, J = F(1), -N*self.tau
        for i in range(m, -1, -1):
            self.theta[i] = theta
            self.D[i] = (w*theta-(z-w*C(i))*J/max(2*i, 1))/(z-w*B(i-1))
            if i:
                pp = F(2*i-1, 2*i)
                rr = F(2*i-2, 2*i-1) if i > 1 else F(1)
                theta, J = ((x*x-pp*u*u)*theta + (1+pp)*x*x*J,
                            rr*((pp*x*x-u*u)*J-(1+pp)*u*u*theta))
        assert self.D[m] == self.nu2/(N+gap)
        self.corrected = [p-d*self.W[m]/self.D[m] for p, d in zip(self.W, self.D)]

        # One-step transfers evaluated at every positive even degree.
        hc, qc = 1/self.scale, kappa/self.scale
        he, qe = -kappa*self.f/self.nu2, self.f/self.nu2
        total = F(0)
        for r in range(N, 1, -1):
            if r % 2 == 0:
                i = r//2
                l = F(r, N)
                minus = (z-w*B(i-1))/N**2
                col = (z-w*C(i))/N**2
                assert hc == self.theta[i]/self.scale
                Z = (w*hc+col*N*u*qc/(l*x))/minus
                Y = (w*x*he/(N*u)+col*qe/l)/minus
                assert Z == N*N*self.D[i]/self.scale
                assert Y == self.corrected[i]
                assert total/minus == Y
                total += minus*F(2, r)*(1+F(1, 2*r-2))*N*u*(x*he-u*qe)
            hc, qc = x*hc-u*qc, F(r-1, r)*(u*hc+x*qc)
            he, qe = x*he-u*qe, F(r-1, r)*(u*he+x*qe)


def check(m, t, slope, rev):
    N, delta = 2*m, t*slope
    z = C(m)+delta
    gamma = slope*(z-t)
    A, V = [F(0)]*(m+1), [F(0)]*(m+1)
    A[m] = F(1)
    for i in range(1, m):
        j = m-i
        A[i] = t*gamma*(4*j+1)/((z-C(i))*(z-t*B(j)))
        V[j] = t*gamma*(4*i+1)/((z-t*C(j))*(z-B(i)))
    s = sum(V[j]*C(j)/(z-B(m-j-1)) for j in range(1, m))
    D = z-t*C(m)
    V[m] = t*gamma/(z-1)-t*s
    wx, wy = F(1), t
    ex, ey = F(0), gamma*(D-1)/(z-1)-D*s
    if rev:
        wx, wy, A, V, ex, ey = wy, wx, V, A, ey, ex
    X = Axis(N, F(12,13), F(5,13), wx, z)
    Y = Axis(N, F(3,5), F(4,5), wy, z)
    P = sum(A[i]*X.S[i]*Y.W[m-i] for i in range(1, m+1))+ex*X.p[m]
    G = sum(V[j]*X.W[m-j]*Y.S[j] for j in range(1, m+1))+ey*Y.p[m]
    R = [2*i*A[i]-2*(m-i)*V[m-i] for i in range(m+1)]
    R[0] -= ey
    R[m] += ex
    d = -R[0]
    assert P-G == sum(R[i]*X.W[i]*Y.W[m-i] for i in range(m+1))
    H = [V[j]*Y.theta[j] for j in range(m+1)]
    H[m] += ey*Y.tau
    top = R[m]*X.D[m]
    raw = U = T = M1 = M2 = F(0)
    for i in range(1, m+1):
        j = m-i
        if i < m:
            M1 += top*H[j]*X.corrected[i]
            M2 += d*Y.D[m]*V[j]*Y.S[j]*X.D[i]
            U += R[i]*X.D[i]*Y.W[j]*H[m]
            h, l = F(2*j,N), F(2*i,N)
            ph = ((1-wy*h*h)/2+(1-wy*h)/(2*N)+delta/N**2)
            pl = ((1-wx*l*l)/2+(1-3*wx*l)/(2*N)+(delta-wx)/N**2)
            k = (1+F(1,N)+2*(delta-t)/N**2)*(l+F(1,2*N))/(2*ph*pl)
            assert V[j] == 2*delta*k/N
        for p in range(i):
            k = m-p
            c = R[i]*Y.W[j]*H[k]-R[p]*V[j]*Y.S[j]*Y.D[k]
            raw += c*(X.D[i]*X.W[p]-X.W[i]*X.D[p])
            if p and i < m:
                T += c*(X.D[i]*X.corrected[p]-X.corrected[i]*X.D[p])
    end = -d*gamma*t*X.D[0]*Y.f/((z-wx)*(z-wy*B(m-1)))
    residual = -X.D[0]*((P-G)*H[m]+d*G*Y.D[m])
    assert raw == top*H[m]+M1+M2+U+T+end+residual


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    count = 0
    for m in range(2, 14):
        for t in (F(1,10**6), F(1,3), F(2,3), F(999999,10**6), F(1)):
            for rev in (False, True):
                check(m, t, 1+2*t, rev)
                count += 1
    print('Exact tilted-projection checks passed', count)
