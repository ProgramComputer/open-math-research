"""Independent spot checks for the two tilted projections, via exact moments.

All polynomial arrays below are in ascending powers of the squared variable,
except the ordinary Legendre recurrence in make_rows. Python 3, no packages.
"""
from fractions import Fraction as F

ONE = [F(1)]


def linear(terms):
    out = [F(0)]
    for c, p in terms:
        out.extend([F(0)] * (len(p)-len(out)))
        for i, f in enumerate(p):
            out[i] += c*f
    return out


def times(p, q):
    return linear((v, [F(0)]*i + q) for i, v in enumerate(p))


def value(p, s):
    ans = F(0)
    for v in reversed(p):
        ans = ans*s + v
    return ans


def C(i):
    return i*(2*i+1)


def B(i):
    return (i+1)*(2*i+1)


def make_rows(m, a):
    prev, curr = [], ONE
    P, S, W = [ONE], [[F(0)]], [ONE]
    for k in range(2*m):
        prev, curr = curr, linear([(F(2*k+1, k+1), [F(0)]+curr),
                                   (-F(k, k+1), prev)])
        if k % 2:
            i = (k+1)//2
            P.append(curr[::2])
            S.append([r*curr[r] for r in range(0, len(curr), 2)])
            odd_deriv = [r*prev[r] for r in range(1, len(prev), 2)]
            W.append(linear([(1, P[i]), (a/(1-a*B(i-1)), odd_deriv)]))
    return P, S, W


class Projection:
    def __init__(self, m, z, w, x, u):
        assert x*x+u*u == 1
        self.s = x*x
        a = w/z
        n = 2*m
        gap = 1/a-C(m)
        k = gap*u/(n*x)
        self.tau = tau = k*u/(n*x)
        P, S, self.W = make_rows(m, a)
        self.P, self.S = P, S
        self.f = f = self.ev(P[m])-tau*self.ev(S[m])
        # The moment of index j for mu_a is 1/(2j+1) - a.  Recover
        # the scalar D(1) by imposing D(p_m) = tau + a*f at this point.
        def correction(poly):
            q, result = F(0), F(0)
            for j in range(len(poly)-2, -1, -1):
                q = poly[j+1] + q*self.s
                result += q*(F(1, 2*j+1)-a)
            return u*u*f*result
        assert self.ev(P[m]) != 0
        self.d0 = (tau+a*f+correction(P[m]))/self.ev(P[m])
        self.apply = lambda p: self.d0*self.ev(p)-correction(p)
        self.D = [self.apply(p) for p in self.W]
        self.theta = [self.apply(S[i])+(1-a*C(i))*f for i in range(m+1)]
        self.y = [self.ev(p)-d*self.ev(self.W[m])/self.D[m]
                  for p, d in zip(self.W, self.D)]
        self.scale = scale = w*(1+k*k)
        assert self.D[m] == (1+k*k)/(n+gap)
        # Use single degree steps to compare the moment calculation
        # with the terminal vectors, normalized columns and correction.
        h, q = 1/scale, k/scale
        g, r = -k*f/(1+k*k), f/(1+k*k)
        accum = F(0)
        for j in range(n, 0, -1):
            if j % 2 == 0:
                i = j//2
                den = z-w*B(i-1)
                gap_i = z-w*C(i)
                assert self.theta[i] == scale*h
                assert den*self.D[i] == scale*(w*h+gap_i*u*q/(j*x))
                assert den*self.y[i] == n*(w*x*g/u+gap_i*r/j)
                assert den*self.y[i] == accum
                accum += den*F(2*j-1, j*(j-1))*n*u*(x*g-u*r)
            factor = F(j-1, j) if j > 1 else F(1)
            h, q = x*h-u*q, factor*(u*h+x*q)
            g, r = x*g-u*r, factor*(u*g+x*r)
        assert self.d0 == scale*(a*h+u*q/x)

    def ev(self, poly):
        return value(poly, self.s)


def check(m, t, slope, rev, pt):
    z = C(m)+t*slope
    gamma = slope*(z-t)
    A, V = [F(0)]*(m+1), [F(0)]*(m+1)
    A[m] = F(1)
    inner = range(1, m)
    for i in inner:
        j = m-i
        A[i] = t*gamma*(4*j+1)/((z-C(i))*(z-t*B(j)))
        V[j] = t*gamma*(4*i+1)/((z-t*C(j))*(z-B(i)))
    S = sum(V[j]*C(j)/(z-B(m-j-1)) for j in inner)
    V[m] = t*(gamma/(z-1)-S)
    ex, ey = F(0), (z-t*C(m))*V[m]/t-gamma/(z-1)
    wx, wy = F(1), t
    if rev:
        A, V, ex, ey, wx, wy = V, A, ey, ex, wy, wx
    X = Projection(m, z, wx, *pt[0])
    Y = Projection(m, z, wy, *pt[1])

    # A point need not solve the secular or joint equations.
    # Evaluate the full bivariate projection of the crossed numerator.
    P = [(A[i], X.S[i], Y.W[m-i]) for i in range(1, m+1)]+[(ex, X.P[m], ONE)]
    G = [(V[j], X.W[m-j], Y.S[j]) for j in range(1, m+1)]+[(ey, ONE, Y.P[m])]
    def line(row, s):
        return linear((a*value(p, s), q) for a, p, q in row)
    px, gx = line(P, X.s), line(G, X.s)
    def project(row, other):
        return sum(a*X.apply(p)*Y.apply(times(q, other)) for a, p, q in row)
    crossed = project(P, gx)-project(G, px)
    # Remove the product endpoint correction, keeping the possible
    # difference P(1,1)-G(1,1) for an independently chosen slope.
    big_gamma = t*gamma/z**2
    correction = big_gamma*X.f*Y.f*(sum(line(P, 1))-sum(line(G, 1))-sum(px)+sum(gx))

    R = [2*i*A[i]-2*(m-i)*V[m-i] for i in range(m+1)]
    R[m] += ex
    R[0] -= ey
    d, top = -R[0], R[m]*X.D[m]
    H = [v*h for v, h in zip(V, Y.theta)]
    H[m] += Y.tau*ey
    U = [Y.ev(p) for p in Y.W]
    Sy = [Y.ev(p) for p in Y.S]
    M1 = M2 = single = double = F(0)
    for i in inner:
        j = m-i
        M1 += X.y[i]*H[j]/H[m]
        M2 += V[j]*Sy[j]*X.D[i]*d*Y.D[m]/(top*H[m])
        single += R[i]*X.D[i]*U[j]/top
        for p in range(1, i):
            k = m-p
            double += ((X.D[i]*X.y[p]-X.y[i]*X.D[p]) *
                       (R[i]*U[j]*H[k]-R[p]*V[j]*Sy[j]*Y.D[k])/(top*H[m]))
    # Cancel the small second denominator explicitly.
    end = -d*big_gamma*X.d0*Y.f*z/((1-wx/z)*wy*(2*m+z/wy-C(m)))
    off_node = -X.d0*(H[m]*(Y.ev(px)-Y.ev(gx))+d*Y.D[m]*Y.ev(gx))
    assert crossed-correction == top*H[m]*(1+M1+M2+single+double)+end+off_node


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    pts = [(F(1)-s*s, 2*s) for s in (F(1, 2), F(1, 40), F(1, 10**5))]
    pts = [(x/(2-x), u/(2-x)) for x, u in pts]
    count = 0
    for m in (2, 3, 5, 8):
        for t in (F(1, 10**12), F(4, 13), F(10**12-1, 10**12), F(1)):
            for rev in (False, True):
                for pt in ((pts[2], pts[1]), (pts[1], pts[0]), (pts[0], pts[0])):
                    check(m, t, F(27, 10), rev, pt)
                    count += 1
    print("Exact direct moment comparisons passed", count)
