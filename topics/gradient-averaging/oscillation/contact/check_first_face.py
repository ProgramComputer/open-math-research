"""Exact tests for first-face.md. Python 3.10+ with assertions enabled."""
from fractions import Fraction as F
from random import Random
from itertools import product


rng = Random(69313)


def sample():
    return F(rng.randint(-8, 8), rng.randint(1, 6))


def run(j, r):
    N = r+4
    weights = [rng.randint(1,8) for i in range(N+1)]
    psi = [F(z,sum(weights)) for z in weights]
    lam = [[F(0) for z in weights] for i in weights]
    for i in range(N):
        if j <= i <= r:
            same = psi[i]/2
            lam[i][r+2] += same
            lam[r+2][N] += same
            if i != r:
                lam[i][r] += psi[i]-same
            for dest in [r+1,r+3]:
                lam[r][dest] += (psi[i]-same)/2
                lam[dest][N] += (psi[i]-same)/2
        else:
            lam[i][N] += psi[i]
    for i in range(N+1):
        assert psi[i]+sum(row[i] for row in lam) == sum(lam[i])+int(i==N)
    h = [F(rng.randint(5,10),5) for _ in range(N)]
    P = 2+abs(sample())
    G = sample()
    g = [G if j<=i<=r or i==r+2 else sample() for i in range(N+1)]
    X = P*sum(u*v for u,v in zip(psi,g))

    def trial(start,delta):
        gradients = [v+delta*int(j<=i<=r) for i,v in enumerate(g)]
        x = [start]
        for t,v in zip(h,gradients):
            x.append(x[-1]-t*v)
        y = [u-v for u,v in zip(x,gradients)]
        obj = start**2/(2*P)-gradients[-1]**2/2
        for l,row in enumerate(lam):
            obj -= psi[l]*gradients[l]*y[l]
            obj += sum(z*gradients[d]*(y[l]-y[d]) for d,z in enumerate(row) if z)
        return obj,x[j]

    mid, xj = trial(X,0)
    p = [sum(z*(g[d]-g[l]) for d,z in enumerate(row)) for l,row in enumerate(lam)]
    wj = g[-1]-sum(p[j:])
    H = sum(h[j:r+1])
    t = h[r]-1
    m = sum(psi[j:r+1])
    E = sum(lam[i][d]*g[d] for i in range(j,r+1) for d in range(r+1,N+1))/m
    Rbar = sum(sum(lam[i][r+1:])*(1+sum(h[j:i])) for i in range(j,r+1))/m
    if j != r:
        assert 1 < Rbar < H-t
    derivative = (trial(X,1)[0]-trial(X,-1)[0])/2
    diagonal = trial(X+P*m,1)[0]+trial(X-P*m,-1)[0]-2*mid
    assert derivative == -m*(xj-Rbar*G)+H*wj+t*m*(E-G)
    assert diagonal == 2*m*Rbar-P*m*m


def directions():
    cases = 0
    for R,t,b,a in product([F(1),F(2),F(5,2)],[F(i,8) for i in range(1,9)],
                           [F(1),F(5,2),F(13)], [F(1),F(3,2)]):
        if R == t:
            continue
        H = R+t
        for lam in [F(1,8),F(1,2),F(3,4),F(1)]:
            pm = H+lam*(2*R-H)
            rho = H*R/(pm*t)-1
            c = b*rho
            L = H*R*a/(pm-H)
            M,q,J,Q = L-t*a,t*b,L+R*a,pm*(b+c)-R*b
            Z = R-t*(1+rho)
            assert 0 < q/M < Q/J <= c/a
            assert M == t*(H*rho+t)*a/Z
            assert J == R**2*a/Z
            assert Q == R**2*b/t
            for U in [F(1),F(3,2),F(4),F(20)]:
                assert Q*(M-U*a)-J*(q-U*c) == Q*M-J*q+U*(J*c-Q*a) > 0
                cases += 1
    return cases


def tangent():
    count = 0
    # Sample the postulated support inequalities before imposing both row components.
    for R, t, z, f in product([F(1),F(2),F(4)], [F(1,4),F(3,4),F(1)],
                               [F(1,8),F(-1,4),F(1,2)], [F(2),F(3)]):
        for Rbar in [F(1), (R+1)/2, R]:
            for M1, gap, slack in product([F(4),F(11)], [F(1,4),F(1,2)], [F(0),F(2)]):
                c = F(1)
                q1 = (M1*gap+R*z*z+slack)/(f-c)
                x = gap-slack/4
                v = -Rbar*z/t
                y = (M1*x-R*z*v)/q1
                assert gap*M1+R*z*z <= (f-c)*q1
                assert M1*x-q1*y-R*z*v == 0
                assert t*y <= Rbar*(f-c)
                count += 1
    return count


if __name__ == '__main__':
    assert __debug__
    total = 0
    for j in range(5):
        for r in range(j,10):
            for _ in range(3):
                run(j,r)
                total += 1
    print("Rows with exits to repeated labels", total)
    print("Ordered directions and positive differences", directions())
    print("Projected second-run bounds", tangent())
