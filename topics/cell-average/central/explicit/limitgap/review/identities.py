"""Independent checks for the radial comparison. Use Python 3 with assertions.

Small finite orders test only identities. No quadrature sign is asserted.
Both angles are encoded by rational cosines and sines. In the column check
the angle b cancels, so use E_N/b and never approximate b numerically.
"""
from fractions import Fraction as F
from itertools import product


def point(k):
    return F(k*k-1, k*k+1), F(2*k, k*k+1)


def solutions(N, x, w):
    # Sequence and derivative. Hold the shift fixed in the second solution.
    P, Z = [F(1), x], [F(0), F(-1)]
    D, V = [F(0), F(1)], [1/w**2, x/w**2]
    for f, g in ((P, D), (Z, V)):
        for k in range(1, N):
            f.append(((2*k+1)*x*f[k]-k*f[k-1])/(k+1))
            g.append(((2*k+1)*(f[k]+x*g[k])-k*g[k-1])/(k+1))
    return P, Z, D, V


def down(N, x, w, H, Q):
    states = [(H, Q)]
    for k in range(N, 0, -1):
        H, Q = x*H-w*Q, F(k-1, k)*(w*H+x*Q)
        states.append((H, Q))
    return states[::-1]


def test(N, t, delta, s_pair, r_pair):
    n, m, eps = N-1, (N-1)//2, F(1, N)
    s, u = s_pair
    r, v = r_pair
    P, Z, D, V = solutions(N, s, u)
    T, R, G, O = solutions(N, r, v)
    C = [(2*i+1)*(i+1) for i in range(m+1)]
    z = C[m]+delta
    d, zeta = z-t*C[m], z-C[m-1]
    chi = (z-t)/(z-1)
    h0 = 5*(1-3*t/z)/2
    K = F((2*n+1)*(2*n-1), n*(n-1))
    e = 3*delta*chi*(1+1/z)/(2*(1-6*t/z)*K*zeta)
    lam = 1-e*h0*v*v
    c = e*(1-h0*v*v)*zeta
    f0 = D[N]+delta*P[n]
    f2 = D[N-2]+zeta*P[n-2]
    f = (1-e)*f0+e*(1-h0*v*v)*f2
    X0 = 1+delta*u*u/N
    X = lam*X0+c*K*(s*s-F(n, 2*n+1))*u*u/N
    M = lam*delta-c*K*u*u
    p = P[N]
    assert f == X*D[N]+s*p*M
    assert (2*N-1)*(X*f0-f*X0) == zeta*s*p*c*K*u*u
    L2 = (t*r)**2+(d*v/N)**2
    beta = (t*r*T[N]-d*v*v*G[N]/N**2)/L2
    gamma = (t*r*R[N]-d*v*v*O[N]/N**2)/L2
    g = t*G[N]+d*T[N]/r

    H = down(N, s, u, F(1), F(0))
    J = down(N, r, v, t*r*r/L2, d*r*v/(N*L2))
    assert H[0][0] == p and J[0][0] == r*beta
    assert H[1][0] == s*p-u*u*Z[N]
    assert G[N-2]-g*J[N-2][0] == -beta*(d+(2*N-1)*(t*r*r-d*v*v/N))
    for k in range(1, N+1):
        assert H[k][0] == u*u*(p*V[k]-Z[N]*D[k])
        assert J[k][0] == r*v*v*(beta*O[k]-gamma*G[k])

    # Check the original secular summands, with delta independent of t.
    for i in range(m+1):
        j = m-i
        summand = t*z*(4*i+1)*C[j]/((z-C[i])*(z-(C[i-1] if i else 0))*(z-t*C[j]))
        if i == m:
            assert delta*summand == t*z/(z-t)*(2*N-1)/zeta
        elif i == 0:
            assert summand == t*chi*C[m]/(d*(z-t))
        else:
            h, l = 2*i*eps, (2*j+1)*eps
            assert h+l == 1
            top = t*(1+eps+2*delta*eps**2)*(h+eps/2)*l*(l+eps)
            assert summand == 2*eps*top/(4*eps**6*(z-C[i])*(z-C[i-1])*(z-t*C[j]))

    for first in (True, False):
        if first:
            x, w, alpha, row = r, v, t, F(1)
            E = down(N, x, w, -d*beta/N**2, t*r*beta/(N*v))
            B = J
            proj = [r*v*v*(beta*R[k]-gamma*T[k]) for k in range(N+1)]
            U = T
            derivative = G
        else:
            x, w, alpha, row = s, u, F(1), t
            E = down(N, x, w, -s*p*M/N**2, p*X/(N*u))
            B = H
            proj = [u*u*(p*Z[k]-Z[N]*P[k]) for k in range(N+1)]
            U = P
            derivative = D
        den = [eps**2*(z-alpha*a) for a in C]
        W = N*w
        # Accumulated numerator in the short-end identity.
        endpoint = -beta*v*v*(t+d/N) if first else s*p*c*K*u*u*(F(1, 2*n+1)+1/delta)
        accum = den[m]*endpoint
        for j in range(m, 0, -1):
            l = (2*j+1)*eps
            i, k = m-j, 2*j+1
            if i:
                coeff = delta*(z-t)*(4*j+1)/((z-row*C[i])*(z-alpha*C[j-1]))
                kappa = (1+eps+2*(delta-t)*eps**2)*(l-eps/2)/(2*eps**2*(z-row*C[i])*den[j-1])
                assert coeff == 2*eps*delta*kappa
            ordinary = U[k-1]+alpha*derivative[k]/(z-alpha*C[j])
            projected = proj[k-1]+alpha*B[k][0]/(z-alpha*C[j])
            residual = ordinary-g*projected if first else X*ordinary-f*projected
            for state, target in ((B[k], N*N*projected), (E[k], residual)):
                a, q = state
                assert W/l*(w*a+x*q)+alpha*a/den[j] == target
            assert accum == den[j]*residual
            accum += W*W*den[j-1]*2*eps/((2*j-1)*eps)*(1-F(1, 4*j))*E[2*j-1][0]


if __name__ == "__main__":
    count = 0
    for N in (7, 17, 47):
        shifts = [(F(1, 10**12), F(1, 10**16)), (F(1, 4), F(6)),
                  (1-F(1, N*N), F(5, 2)), (F(1), F(1, 10**12)), (F(1), F(5))]
        for pair, s, r in product(shifts, (point(3), point(N)), (point(4), point(N))):
            test(N, *pair, s, r)
            count += 1
    print(f"PASS for {count} inputs in both orders")
