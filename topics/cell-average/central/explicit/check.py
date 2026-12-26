"""Regression checks with rational shifts, including points away from nodes."""
from fractions import Fraction as Q
from itertools import product


def data(x, N):
    w2 = 1 - x*x
    P, Z = [Q(1), x], [Q(0), Q(-1)]
    for a in P, Z:
        for j in range(1, N):
            a.append(((2*j+1)*x*a[j] - j*a[j-1])/(j+1))

    def derivatives(a):
        return [k*(a[k-1] - x*a[k])/w2 for k in range(1, N+1, 2)]

    return P, Z, derivatives(P), derivatives(Z)


def transfer(x, N, h, y):
    """Given the final h and the underlying p_N, return its backward state."""
    w2 = 1 - x*x
    p, H = [None]*(N+1), [None]*(N+1)
    p[N], H[N] = y, h
    for k in range(N, 0, -1):
        p[k-1] = x*p[k] + H[k]/k
        H[k-1] = x*H[k] - k*w2*p[k]
    return p, H[1::2]


def test(n, t, delta, s, r):
    N, m = n+1, n//2
    u, v = 1-s*s, 1-r*r  # squares
    C = [Q((2*i+1)*(i+1)) for i in range(m+1)]
    z = C[m]+delta
    a, b = 1/z, t/z
    d, zeta = z-t*C[m], z-C[m-1]
    rho = delta*(z-t)/((z-1)*d)
    K = Q(4*n*n-1, n*(n-1))
    h = 5*(1-3*b)/2
    e = 3*rho*d*(1+a)/(2*(1-6*b)*K*zeta)
    L2 = t*t*r*r+d*d*v/(N*N)
    P, Z, D, DZ = data(s, N)
    V, U, T, DU = data(r, N)
    p = P[N]
    beta = (t*r*V[N]-d*v*T[m]/N**2)/L2
    gamma = (t*r*U[N]-d*v*DU[m]/N**2)/L2
    f0 = D[m]+delta*P[n]
    f2 = D[m-1]+zeta*P[n-2]
    fbar = (1-e)*f0+e*f2
    F = fbar-e*h*v*f2
    l = t*T[m]+d*V[N]/r
    X0 = 1+delta*u/N
    X2 = X0+zeta*u*(2*n-1)/(N*(n-1))*((2*n+1)*s*s/n-1)
    X = (1-e)*X0+e*(1-h*v)*X2
    M = (1-e*h*v)*delta-e*(1-h*v)*zeta*K*u
    assert F == X*D[m]+s*p*M
    c = 1-2*h/(3*(1-b))+h*r*r
    E = (1-b)*s*(-delta*r*r*(1-fbar/z)+e*h*delta*r*r*v*(1-f2/z)
                 -e*c*zeta*K*u*v)

    hx, H = transfer(s, N, Q(1), Q(0))
    jy, J = transfer(r, N, t*r*r/L2, r*d/(N*N*L2))
    cx, DX = transfer(s, N, -s*M*p, p*X/u)
    cy, DY = transfer(r, N, -beta*d, beta*t*r/v)
    for i in range(m+1):
        assert H[i] == u*(p*DZ[i]-Z[N]*D[i])
        assert J[i] == r*v*(beta*DU[i]-gamma*T[i])
        assert DX[i] == X*D[i]-F*H[i]
        assert DY[i] == T[i]-l*J[i]

    # Original contractions in the Legendre product expansion. Keep F as
    # multiplier also off the node equations. Compare both extensions below.
    orig = p*beta*E
    for i in range(m+1):
        j = m-i
        qij = delta*(z-t)*(4*j+1)/((z-C[i])*(z-t*(C[j-1] if j else 0)))
        ux = -u*DZ[i]+s*(1-a*C[i])
        phi = -p*ux-u*Z[N]*D[i]
        val = V[2*j]+t*T[j]/(z-t*C[j])
        vy = -v*U[2*j]-b*r+t*(-v*DU[j]+r*(1-b*C[j]))/(z-t*C[j])
        psi = -r*(beta*vy+gamma*v*val)
        orig += qij*(phi*val+(X*D[i]-F*phi)*psi)

    common = rho*X*J[m]+rho*d*beta*(
        u*Z[N]-a*s*p-(1-a)*s*p*u*e*zeta*K*(1-2*h*v/(3*(1-b)))/delta)
    c0 = (2*n+1)/zeta
    rev = common+c0*X0+c0*(X*f0-F*X0)*J[0]
    fwd = common+1-s*p*M*J[0]-rho*d/(z-t*C[m-1])*(
        H[0]*(T[m-1]-F*J[m-1])+X*J[m-1])
    for i in range(1, m):
        j = m-i
        pre = delta*(z-t)*(4*j+1)
        left = pre/((z-C[i])*(z-t*C[j-1]))
        right = pre/((z-t*C[i])*(z-C[j-1]))
        jw = v*jy[2*j]+t*J[j]/(z-t*C[j])
        hw = u*hx[2*j]+H[j]/(z-C[j])
        fwd += left*(H[i]*(v*cy[2*j]+t*DY[j]/(z-t*C[j])+(l-F)*jw)
                     +X*D[i]*jw)
        rev += right*(J[i]*(u*cx[2*j]+DX[j]/(z-C[j]))+T[i]*hw)
    correction = rho*(l-F)*(a*s*p-u*Z[N])*J[m]
    assert rev == fwd == orig-correction


if __name__ == "__main__":
    count = 0
    for params in product([4, 6, 14, 32], [Q(1, 4), Q(8, 9), Q(1)],
                          [Q(11, 7), Q(5)], [Q(1, 30), Q(14, 15)],
                          [Q(1, 333), Q(4, 5)]):
        test(*params)
        count += 1
    print("Exact projection comparisons:", count)
