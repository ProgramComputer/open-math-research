"""Independent checks for the terminal-demand lemmas. Python 3.10+, stdlib."""

from fractions import Fraction as Q
from itertools import accumulate, product
from math import prod


def check_arc_grid():
    """Test a single reverse arc at every cut, including unit-step suffixes."""
    count = 0
    N = 5
    for h in product(map(Q, (1, '3/2', '15/8', 2)), repeat=N):
        s = list(accumulate(h, initial=Q(0)))
        p = [prod((a-1 for a in h[:j]), start=Q(1)) for j in range(N+1)]
        for l in range(1, N):
            for i in range(l):
                previous = A = B = Q(0)
                for r in range(i+1, N+1):
                    if not p[r]:
                        break  # the contrapositive trials only use positive products
                    q = min(l, r)
                    J = p[i] if (q-i) % 2 else 0
                    if r <= l:
                        assert J + previous == p[i] >= p[r]
                        start = Q((-1)**r) / p[r]
                        g = start
                        for step in h[:i]:
                            g *= 1-step
                        A += p[r]*g
                        B += p[r]*(1+g*(1+s[l]-s[r]))
                    assert A == -J
                    assert B >= -(1-p[r])*(q-i)-J*(s[l]-s[q])
                    previous = J
                    count += 1
    return count


def endpoint(h, m, beta):
    """Reinsert the terminal gradient and work directly with all residuals."""
    N = len(h)
    sites = range(N)
    s = list(accumulate(h, initial=Q(0)))
    T = m*(m-1)
    M = sum(beta[i]*(1+s[i]) for i in sites)
    assert sum(beta) == 1 and min(beta) >= 0
    assert (m-1)*(M+m) == m*s[N] and m*m < 1+2*s[N]
    b = [(1-1/m)*w for w in beta]
    # Solve H_i=A_i in the unscaled history form.
    src = [m*(h[i]-b[i]-h[i]*sum(b[i+1:])) for i in sites]
    assert sum(src) == T
    flow = {(-1, N):m}
    for i in sites:
        flow[-1,i] = src[i]
        flow[i,N] = T*beta[i]
    # Direct all excess to site zero, then redistribute there.
    for i in range(1,N):
        flow[i,0] = src[i]
        flow[0,i] = T*beta[i]
    for j in range(-1, N+1):
        balance = sum(w*((v == j)-(u == j)) for (u,v), w in flow.items())
        assert balance == m*m*((j == N)-(j == -1))

    # Any lifted values work because the full flow cancels them.
    u = [Q(7-i*i,5) for i in range(N+1)] + [Q(0)]
    count = 0
    start = Q(1)
    for j in range(1,N+1):
        if h[j-1] == 1:
            break
        start /= 1-h[j-1]
        q = sum(beta[:j])
        P = sum(beta[i]*(s[j]-1-s[i]) for i in range(j))
        H, Z = 1+(m-1)*q, T-s[j]-(m-1)*P
        if j == N:
            assert H == m and Z == M-s[j]+P == 0
        for b0,k in product(map(Q, (-1,0,1)), map(Q, (0,'2/3'))):
            x = [start]
            g = []
            for i in sites:
                g.append(x[i] if i < j else b0)
                x.append(x[i]-h[i]*g[i])
            g += [k, Q(0)]
            y = [x[i]-g[i] for i in range(N+1)] + [Q(0)]
            assert x[j] == 1
            full = start**2 - m*m*(2*u[N]+k*k) - 2*sum(
                w*(u[l]-u[i]-g[i]*(y[l]-y[i])) for (l,i),w in flow.items())
            rev = sum(w*(b0-g[i])*y[l] for (l,i),w in flow.items()
                      if 0 <= i < j <= l < N)
            reduced = (start**2 - (H-Z*b0)**2 - 2*rev
                       - 2*T*((1-q)*b0-(M-s[j]+P)*b0**2))
            assert full == reduced + (m*k-H+Z*b0)**2
            if beta[-1] == 1 and j < N:
                D = 1+s[N-1]
                z = m*(h[-1]-1)
                assert reduced == (start**2-1-2*s[j]*b0
                                   +(D**2-s[j]**2-z**2)*b0**2-2*rev)
            count += 1
    return count


def check_constants():
    for p,c,f,u in ((Q(23,25), Q(3,20), Q(5,12), Q(0)),
                    (Q(19,20), Q(1,12), Q(1,3), Q(7,3))):
        E = c/(2*p*p*(1+p))
        assert p*p < 1-c
        B = p*(1+p)/4 - (1-p)*E - (Q(1,4)+u)*c/(2*p)
        AC = c*(1+E+u*c/p)/p
        assert B > f and AC < f*f
    assert 32**2 - 3 - 30*(34+Q(1,64)) == Q(17,32)


if __name__ == "__main__":
    check_constants()
    cases = [
        ((2,)*8, 5, (0,)*7+(1,)),
        ((2,2,2,2,'7/4'), 4, (0,0,0,0,1)),
        ((2,2,2,2,1), 4, (0,0,0,'1/2','1/2')),
        ((2,2,2,'3/2','3/2'), 4, ('1/15',0,0,0,'14/15')),
    ]
    probes = sum(endpoint(list(map(Q,h)),Q(m),list(map(Q,b))) for h,m,b in cases)
    print(f"PASS. {check_arc_grid()} reverse-arc checks and {probes} full endpoint tests.")
