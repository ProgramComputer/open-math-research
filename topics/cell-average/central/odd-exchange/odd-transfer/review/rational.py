"""Rational identity tests and scalar margins for the odd profile. Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def constants():
    E = Q(1, 8192)
    m = 4096
    log2 = Q(".693148")
    assert 2 * sum(Q(1, k * 3**k) for k in range(1, 18, 2)) + Q(9, 4*19*3**19) < log2
    assert sum(Q(1,i*i) for i in range(1,17))+Q(1,16) < Q("1.65")
    h = 1 + 12*log2
    assert (Q(1, 3) + 4*log2/9 + (1+E)*h/m)/(1-E) < Q(".6438")
    assert (1 + E + 6*E**2)**2 < Q("1.001")
    assert Q("1.001")*9*(Q("1.65")+2*h/m) < 15
    assert 15+2*E < Q("15.01")
    assert 3*(Q("15.01")+Q("8.01")*E) < 46
    turn = Q("3.02")
    assert 3*(1+Q("2.01")*E**2) < turn*(1-46*E)
    inverse = 1/((1-turn*E)*(1-46*E))
    assert inverse < 1+50*E < Q("1.007")
    assert (1+46*E)*inverse < Q("1.02")
    assert 3*inverse < Q("3.03")
    assert Q("3.03")*Q("1.001") < Q("3.05")
    assert Q("1.02")*Q("1.001") < Q("3.05")*Q(".34")
    assert (1+50*E)*(1+Q("2.01")*E**2) < Q("1.02")*Q(".992")
    assert Q(".992")**2 < Q(63, 64)
    assert 16*2*Q("1.01")**2 < 34
    assert 46+turn*(1+46*E)+6*E*(1+46*E) < 50
    assert 1-(1+E)*Q("1.001")**2/4 > Q(".749")
    assert Q(".749")-Q(".73") > 122*E
    assert 1-(1+E)*Q("1.95")**2/4 > 0
    for c, minimum in [(Q("1.001"),1), (Q("1.95"),Q("1.949")), (250,249), (513,512)]:
        assert c*(1-(c*E)**2/6) > minimum
    assert 2 < (Q(".73")*Q("1.949"))**2
    alpha = Q(".063")
    assert 513*E < alpha
    assert turn*Q("2.24")*alpha/(1-alpha**2/2) < Q(".5")
    assert Q(".3562")*(1-E/2) > Q(".356")
    assert Q(".134")+Q(".032")+Q(".0001")+Q(".0041")+Q(".004") < Q(".175")
    assert Q(".356") > max(Q(".1796")+Q(".175"), Q(".3541"))
    # Transfer and trigonometric margins.
    assert 1-alpha**2/6 > Q(".9993")
    assert (Q(1, 3)+alpha**2/120)/(1-alpha**2/2) < Q(".335")
    assert Q(".335")*(1+E) < Q(".34")
    assert 3*(1+Q(".335")*alpha**2) < Q("3.03")
    assert Q(10, 3)/Q(".9993") < Q("3.36")
    assert Q(".8")**2 / (Q(".9993")*Q(".9986")) < Q(".802")**2
    assert Q(".25")+alpha/(6*(1-alpha/4)) < Q(".261")
    assert Q(".5")+alpha/8 < Q(".51")
    assert 16*alpha+Q("3.36") < Q("2.1")**2
    assert Q("3.36") < Q("1.834")**2 and alpha < Q(".251")**2
    assert (Q("2.1")*15/16+Q("1.834")/16+Q(".251")*(Q(1,64)+Q(1,2)))/6 < Q(".38")
    assert Q("1.41")**2+alpha+Q("3.36") < Q("2.8")**2
    assert 1+13*log2 < Q("10.1")
    assert Q("1.35")**3*Q("1.5")/4 < Q(".97")**2
    assert 2/Q("3.14")*(1+1/(2*Q("1.35")**2)) < Q(".91")**2
    assert E*513*Q("1.733")/(2*(1-E))+1/(2-E) < Q(".56")
    # Exterior coefficients.
    tau = Q("1.003")
    assert Q(499,497) < tau**2
    assert Q(1,249)+2*E < Q(".0043")
    h = 1-Q(".0043")
    k0 = (1+Q("1.01")*E)*Q("1.25")/(1-E/h)
    assert k0/h < Q("1.27")
    c = k0*(1+E/(2*h))
    assert c < Q("1.252") and (c*tau)**2 < Q("1.27")**2*h
    assert 2*(1+Q("1.01")*E)*(1+E/(2*(1-2*E)))*Q("1.25") < Q("2.51")
    assert Q("2.51")*tau*2*Q("1.17")/(1-2*E) < Q("6.1")


def C(i):
    return i*(2*i+1)


def B(i):
    return (i+1)*(2*i+1)


def poly_value(p, s):
    return sum(c*s**k for k,c in enumerate(p))


class Axis:
    """Evaluate the projected columns directly by the endpoint-modified moments."""
    def __init__(self,m,z,w,x,tilt):
        N = 2*m
        D = self.D = z/w-C(m)
        a, s = w/z, x*x
        self.t = tilt*D*(1-s)/(N*N*s)
        self.scale = w*(1+D*self.t)
        poly = [[Q(1)],[Q(0),Q(1)]]
        for k in range(2,N+1):
            prev = [0]+poly[-1]
            prev2 = poly[-2]+[0,0]
            poly.append([((2*k-1)*c-(k-1)*d)/k for c,d in zip(prev,prev2,strict=True)])
        p = [row[::2] for row in poly[::2]]
        S = [[2*i*c for i,c in enumerate(row)] for row in p]
        W = [[((1-a*C(i))*c+a*d)/(1-a*B(i-1)) for c,d in zip(row,der,strict=True)]
             for i,(row,der) in enumerate(zip(p,S,strict=True))]
        self.P, self.S, self.W = ([poly_value(row,s) for row in rows] for rows in (p,S,W))
        self.f = self.P[m]-self.t*self.S[m]

        def adjust(row):
            return (1-s)*self.f*sum(c*s**(k-1-j)*(Q(1,2*j+1)-a)
                                  for k,c in enumerate(row) for j in range(k))

        assert self.P[m]
        const = (self.t+a*self.f+adjust(p[m]))/self.P[m]
        self.d = [const*v-adjust(row) for v,row in zip(self.W,W,strict=True)]
        self.theta = [const*v-adjust(row)+(1-a*C(i))*self.f
                      for i,(v,row) in enumerate(zip(self.S,S,strict=True))]
        assert self.d[m]*w*(N+D) == self.scale
        self.corrected = [v-d*self.W[m]/self.d[m] for v,d in zip(self.W,self.d,strict=True)]


def trial(m,t,reverse,tilt):
    N, M = 2*m, C(m)
    sigma = Q(13,5)  # Arbitrary slope. Retain both off-node residuals.
    delta = t*sigma
    z = M+delta
    gamma = sigma*(z-t)
    rng = range(1,m)
    A = [Q(0)]*(m+1)
    V = A.copy()
    A[m] = Q(1)
    for i in rng:
        j = m-i
        A[i] = t*gamma*(4*j+1)/((z-C(i))*(z-t*B(j)))
        V[j] = t*gamma*(4*i+1)/((z-t*C(j))*(z-B(i)))
    S = sum(V[m-i]*C(m-i)/(z-B(i-1)) for i in rng)
    V[m] = t*(gamma/(z-1)-S)
    ex, ey = Q(0), (z/t-M)*V[m]-gamma/(z-1)
    wx, wy = Q(1), t
    # Recheck both discrete summation identities in the original order.
    for w,r in [(Q(1),t),(t,Q(1))]:
        f = [C(i)/(z-w*C(i)) for i in range(m)]
        g = [B(i)/(z-r*B(i)) for i in range(m)]
        dsum = sum(f[i]*(g[m-i]-g[m-i-1]) for i in rng)
        assert dsum == sum((f[i]-f[i-1])*(g[m-i]-g[0]) for i in rng)
        if w == t:
            assert t*(1-t/z)*dsum == S/sigma
    if reverse:
        wx, wy, ex, ey, A, V = wy, wx, ey, ex, V, A
    x, y = Q(399,401), Q(5,13)
    X,Y = Axis(m,z,wx,x,True), Axis(m,z,wy,y,tilt)
    R = [2*i*A[i]-2*(m-i)*V[m-i] for i in range(m+1)]
    R[m] += ex
    R[0] -= ey
    H = [V[j]*Y.theta[j] for j in range(m+1)]
    H[m] += Y.t*ey
    top = R[m]*X.d[m]
    d = -R[0]
    beta = d*Y.d[m]*X.scale/(top*Y.scale)
    assert top/X.scale == A[m]/wx*(1-(X.D-ex/A[m])/(N+X.D))
    assert d*Y.d[m]/Y.scale == V[m]/wy*(1-(Y.D-ey/V[m])/(N+Y.D))
    assert H[m]/Y.scale == V[m]/wy*(1-(Y.D-ey/V[m])*Y.t*wy/Y.scale)
    direct = first = second = single = double = Q(0)
    for i in range(1,m+1):
        j = m-i
        if i<m:
            first += V[j]*Y.theta[j]*X.corrected[i]/(sigma*Y.scale)
            second += V[j]*beta*Y.S[j]*X.d[i]/(sigma*X.scale)
            single += R[i]*X.d[i]*Y.W[j]*H[m]
        for p in range(i):
            k = m-p
            q = R[i]*Y.W[j]*H[k]-R[p]*V[j]*Y.S[j]*Y.d[k]
            direct += (X.d[i]*X.W[p]-X.W[i]*X.d[p])*q
            if p>0 and i<m:
                double += (X.d[i]*X.corrected[p]-X.corrected[i]*X.d[p])*q
    res1 = sum(R[i]*X.W[i]*Y.W[m-i] for i in range(m+1))
    res2 = sum(V[j]*Y.S[j]*X.W[m-j] for j in range(1,m+1))+ey*Y.P[m]
    direct += X.d[0]*(H[m]*res1+d*Y.d[m]*res2)
    endpoint = -t*(z-t)/(z-wx)*beta*X.d[0]*Y.f/(X.scale*Y.scale)
    norm = top*sigma*Y.scale
    assert direct/norm == H[m]/(sigma*Y.scale)+first+second+endpoint+(single+double)/norm
    if tilt:
        return
    # Determine the exterior solution from p_N=0 and (1-y^2)p'_N=1.
    sol = [Q(0)]*(N+1)
    sol[N-1] = Q(1,N)
    for k in range(N-1,0,-1):
        sol[k-1] = ((2*k+1)*y*sol[k]-(k+1)*sol[k+1])/k
    c = [Q(0)]
    for j in rng:
        lam = Q(2*j*(2*j+1),4*j+1)
        assert Y.theta[j] == lam*(sol[2*j-1]-sol[2*j+1])
        c.append(V[j]*lam/delta)
    g = [z/wx-B(i-1) for i in range(m+1)]
    for J in rng:
        w = X.corrected
        part = c[1]*sol[1]*w[m-1]-c[J]*sol[2*J+1]*w[m-J]
        for j in range(1,J):
            i = m-j
            diff = c[j+1]*g[i]/g[i-1]-c[j]
            assert abs(diff) <= c[j]*(Q(1,i)+Q(1,j))
            part += sol[2*j+1]*(diff*w[i]+c[j+1]*(w[i-1]-g[i]*w[i]/g[i-1]))
        part += sum(V[j]*Y.theta[j]*w[m-j]/delta for j in range(J+1,m))
        assert t*part/wy == first


def radial_result(path):
    # Use after the prior checker has verified consistency of all 679 slices.
    lines = [s.split() for s in Path(path).read_text().splitlines() if s.startswith('Worst ')]
    assert len(lines) == 2
    for index, (_, order, *v, reported) in enumerate(lines):
        assert int(order) == index
        d, row, col, both, weight = map(Q, v)
        loss = d+Q(".35")*(row+col)+Q(".1225")*both+Q("1.4")*weight
        assert abs(loss-Q(reported)) < Q("1e-14")
        assert loss < Q(".134")
    print("Both prior sample losses below .134")


if __name__ == "__main__":
    constants()
    weights = (Q(1,10**12),Q(1,6),Q(5,7),1-Q(1,10**12),Q(1))
    cases = list(product((2,3,4,7,11),weights,(False,True),(False,True)))
    for case in cases:
        trial(*case)
    print("Scalar margins passed. Exact rational projections passed", len(cases))
    for path in sys.argv[1:]:
        radial_result(path)
