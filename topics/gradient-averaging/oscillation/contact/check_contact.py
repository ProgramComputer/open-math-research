"""Reproducible algebra checks for planar-contact.md. Python 3.10+, no packages."""
from fractions import Fraction as F
from itertools import product
from random import Random


rng = Random(69312)


def sample():
    return F(rng.randrange(-12, 13), rng.randrange(1, 10))


def row_check(r, s, N):
    """The two runs occupy 0..r and r+1..s. All targets lie after s."""
    weights = [rng.randrange(1, 12) for i in range(N+1)]
    psi = [F(w, sum(weights)) for w in weights]
    lam = [[F(0) for j in weights] for i in weights]
    runs = ((0, r), (r+1, s))
    # Each source starts a path to N. Cycles supply returns in both runs.
    for i in range(s+1, N):
        lam[i][N] += psi[i]
    for j, end in runs:
        for i in range(j, end+1):
            if i != end:
                lam[i][end] += psi[i]
            d = rng.randint(s+1, N)
            lam[end][d] += psi[i]
            if d < N:
                lam[d][N] += psi[i]
        for d in range(s+1, N):
            t = rng.randint(j, end)
            z = abs(sample())+1
            lam[end][d] += z
            lam[d][t] += z
            if t != end:
                lam[t][end] += z
        if end != j:
            lam[end][j] += 2
            lam[j][end] += 2
    for i in range(N+1):
        assert sum(lam[i]) + int(i == N) == psi[i]+sum(row[i] for row in lam)

    h = [F(rng.randint(4, 8), 4) for i in range(N)]
    P = abs(sample())+2
    g = [sample()]*(r+1) + [sample()]*(s-r) + [sample() for _ in range(s+1, N+1)]
    X = P*sum(v*z for v, z in zip(g, psi))

    def direct(start, labels):
        x = [start]
        for v, step in zip(labels, h):
            x.append(x[-1]-step*v)
        y = [xi-v for xi, v in zip(x, labels)]
        # Unshortened interpolation form including the minimizer arcs.
        val = start**2/(2*P) - labels[N]**2/2
        for i, row in enumerate(lam):
            val -= psi[i]*labels[i]*y[i]
            val += sum(z*labels[t]*(y[i]-y[t]) for t, z in enumerate(row) if z)
        return val, y

    mid, y = direct(X, g)
    p = [sum(z*(g[t]-g[i]) for t, z in enumerate(row)) for i, row in enumerate(lam)]
    for j, end in runs:
        G = g[j]
        alpha = sum(psi[j:end+1])
        rho = [sum(row[j:end+1]) if i > end else 0 for i, row in enumerate(lam)]
        m = sum(lam[end][end+1:])
        E = sum(z*v for z, v in zip(lam[end][end+1:], g[end+1:]))/m
        assert m == alpha+sum(rho)
        t, H = h[end]-1, sum(h[j:end+1])
        w = g[N]-sum(p[j:])
        plus = [v+int(j <= i <= end) for i, v in enumerate(g)]
        minus = [v-int(j <= i <= end) for i, v in enumerate(g)]
        derivative = (direct(X, plus)[0]-direct(X, minus)[0])/2
        assert derivative == -m*y[end]+sum(u*v for u,v in zip(y,rho))+H*w-t*m*(G-E)
        diagonal = direct(X+P*alpha, plus)[0]+direct(X-P*alpha, minus)[0]-2*mid
        assert diagonal == 2*H*alpha-P*alpha**2-2*t*m


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]


def det(x,y):
    return x[0]*y[1]-x[1]*y[0]


def local_slope():
    # Sample a nonterminal run with arbitrary slope and distinct exit targets.
    cases = 0
    for R, t, a, b in product([F(1),F(2),F(5,2)], [F(1,3),F(1,2),F(1)],
                               [F(1),F(3,2)], [F(1,2),F(2)]):
        if R == t:
            continue
        for j, l in product([F(0),F(1,4),F(1)], repeat=2):
            c = (R-t)*b/(R+t)+j
            L = 2*t*R*a/(R-t)+l
            C, X = (a,-c), (L-t*a,-t*b)
            assert det(C,X) >= 0
            for z in [F(1,4),F(1,2),F(3,4)]:
                slope = -z*X[1]/X[0]
                assert 0 < slope < c/a
                # D exposes the tied exit targets and beats C at the given slope.
                f = c+1
                d = a-slope/2
                D = (d,-f)
                assert det(C,D) < 0
                assert dot(D,(1,-slope)) > dot(C,(1,-slope))
                for eta, slack in product([F(1,8),F(1,3),F(1,2)], [F(0),F(1)]):
                    delta = (-eta*slope,-eta)
                    E = (D[0]-delta[0],D[1]-delta[1])
                    assert E[0] <= a
                    assert dot(E,(1,-slope)) == dot(D,(1,-slope))
                    assert dot(D,delta) > dot(delta,delta) > 0
                    assert dot(D,D) > dot(E,E)
                    W = (L+R*a,-R**2*b/t-slack)
                    assert dot(W,delta) >= dot(X,delta) > 0
                    cases += 1
    return cases


def confinement():
    # Test the step using sampled labels and actual support comparisons.
    # Use both signs of tilt and lifts not assumed to be positive in the n frame.
    counts = [0,0,0]
    for q in [F(i,4) for i in range(-3,4)]:
        gamma, sigma = (1-q*q)/(1+q*q), 2*q/(1+q*q)
        a = gamma
        k = (a,-sigma)
        for c, b in [(F(1),F(1)),(F(1),F(3,2)),(F(2),F(3))]:
            A, C = (a,b), (a,-c)
            for d, z in product([a,a/2,F(0),-a], [F(i,2) for i in range(-8,9)]):
                g = (d,z)
                if d == a and not -c <= z <= b:
                    continue
                for u,v in product([F(i,2) for i in range(-8,9)], repeat=2):
                    y = (u,v)
                    if dot(k,y) <= 1 or dot(g,y) < max(dot(h,y) for h in [A,C,k]):
                        continue
                    x = (u+d,v+z)
                    if dot(k,x) <= 1 or x[0] <= 0 or abs(x[1]) > c:
                        continue
                    assert u > 0 and v == 0 and d == a
                    for t in [F(0),F(1,2),F(1)]:
                        assert u-t*d > 0 and abs(v-t*z) <= c
                        counts[(sigma > 0)-(sigma < 0)+1] += 1
    assert all(counts)
    return counts


if __name__ == '__main__':
    assert __debug__
    rows = 0
    for N in range(4,12):
        for s in range(1,N-2):
            for r in range(s):
                row_check(r,s,N)
                rows += 2
    print("Run derivatives and minimized diagonals", rows)
    print("Admissible local slope comparisons", local_slope())
    print("Confinement steps by tilt", confinement())
