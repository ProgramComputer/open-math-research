"""Exact regression tests for second-contact.md and rank-limit.md.

Only Python 3.10+ is needed. Use python3 -B review/check.py with assertions.
Finite probes check algebra on balanced trial flows. They do not impose
optimality, interpolation or positive semidefiniteness except where stated.
"""
from fractions import Fraction as F
from itertools import permutations, product


def paths(N, routes, circuits=()):
    """Convert weighted paths from the minimizer to N and cycles into flow."""
    total = sum(w for w, _ in routes)
    psi = [F(0)] * (N + 1)
    arcs = [[F(0)] * (N+1) for _ in psi]
    for w, path in routes:
        assert path[-1] == N
        psi[path[0]] += F(w, total)
        for i, j in zip(path, path[1:]):
            arcs[i][j] += F(w, total)
    for w, path in circuits:
        assert path[0] == path[-1] and N not in path
        for i, j in zip(path, path[1:]):
            arcs[i][j] += F(w, total)
    return psi, arcs


def hessians(P, h, psi, arcs):
    """Build Hessians by collecting the original interpolation residuals.

    Order the coordinates as g[0],...,g[N],x[0]. Start from -g[N]^2/2
    and products g[j]*(y[i]-y[j]) for each multiplier i to j, including
    injections with y[star]=0. The u terms cancel by conservation.
    """
    N = len(h)
    assert sum(psi) == 1 and not any(arcs[N])
    for i in range(N+1):
        assert psi[i] + sum(row[i] for row in arcs) == sum(arcs[i]) + int(i == N)
        assert arcs[i][i] == 0
    H = [[F(0)]*(N+2) for _ in range(N+2)]
    H[-1][-1], H[N][N] = 1/P, -F(1)
    y = [[-h[k] if k < i else -F(k == i) for k in range(N+1)] + [F(1)]
         for i in range(N+1)]
    y.append([F(0)]*(N+2))
    for i, row in enumerate(arcs + [psi]):
        for j, weight in enumerate(row):
            if not weight:
                continue
            for k, (u, v) in enumerate(zip(y[i], y[j])):
                H[j][k] += weight*(u-v)
                H[k][j] += weight*(u-v)
    assert H[-1][:-1] == [-w for w in psi]
    M = [[a-b[-1]*c[-1]/H[-1][-1] for a, c in zip(b[:-1], H[:-1])] for b in H[:-1]]
    return H, M


def rank_rows():
    trials = 0
    steps = [F(1), F(4,3), F(2), F(7,2)]
    for N in range(2,6):
        for order in permutations(range(N)):
            for offset, P in enumerate([F(2), F(13,4), F(11,2), F(12)]):
                h = [steps[(j+offset) % 4] for j in range(N)]
                routes = [(3, [N]), (5, list(order)+[N]), (1, [0, N]),
                          (2, [order[1], N])]
                cycles = [(2, [0, N-1, 0])] if offset%2 else []
                psi, lam = paths(N, routes, cycles)
                H, M = hessians(P, h, psi, lam)
                s = [sum(h[:i]) for i in range(N+1)]
                assert sum(map(sum, M)) == 1+2*sum(h)-P
                beta = [row[N] for row in lam]
                assert M[N][N] == 1-P*psi[N]**2
                assert M[0][0] == 2*psi[0]-P*psi[0]**2-2*(h[0]-1)*sum(row[0] for row in lam)
                for i in range(N):
                    assert M[i][N] == (h[i]*(psi[N]+sum(beta[:i+1]))
                                       -beta[i]-P*psi[N]*psi[i])
                    assert sum(M[i]) == (h[i]+(1+s[i]-P)*psi[i]
                                         +sum(row[i]*(s[i]-s[j]) for j, row in enumerate(lam)))
                    if not psi[i]:
                        assert M[i][N] > 0
                for i in range(1,N+1):
                    tail = h[i]*sum(row[0] for row in lam[i+1:]) if i < N else 0
                    assert M[0][i] == ((h[0]-P*psi[0])*psi[i]
                                       +(h[0]-1)*lam[0][i]-lam[i][0]-tail)
                trials += 1
    return trials


def two_runs():
    trials = 0
    for u, v in product(range(1,5), repeat=2):
        r, s, N = u-1, u+v-1, u+v+3
        # A and D recur after the second run. Some exits to them are
        # early. Reverse flow within each run and in the suffix is legal.
        routes = [(1, [N]), (2, [s+3, N]), (3, [r, s+3, N]),
                  (4, list(range(s+1))+[N])]
        routes += [(i+1, [i, s+1, N]) for i in range(u)]
        routes += [(j+1, [r, j, s+2, N]) for j in range(u,s+1)]
        cycles = [(3, [s+1, s+2, s+3, s+1])]
        if r > 0:
            cycles.append((5, [0, r, 0]))
        if s > u:
            cycles.append((7, [u, s, u]))
        psi, lam = paths(N, routes, cycles)
        for t, T, P in product([F(0), F(1,3), F(1)], [F(0), F(3,4), F(1)],
                               [F(5,2), F(9)]):
            h = [F(5+i%6, 5) for i in range(N)]
            h[r], h[s] = 1+t, 1+T
            H, M = hessians(P, h, psi, lam)
            for A, D in [(F(2), F(-2)), (F(-3,2), F(4,5))]:
                g = [A]*u + [D]*v + [A, D, F(-1), F(3)]
                start = P*sum(a*b for a, b in zip(psi, g))
                data = g + [start]
                adj = [sum(z*val for z, val in zip(row, data)) for row in H]
                assert not adj[-1]
                def run(j, l):
                    exits = [(i, k, lam[i][k]) for i in range(j,l+1)
                             for k in range(l+1,N+1) if lam[i][k]]
                    m = sum(z for _, _, z in exits)
                    bar = sum(z*(1+sum(h[j:i])) for i, k, z in exits)/m
                    E = sum(z*g[k] for i, k, z in exits)/m
                    return P*m, bar, E
                p, b, E = run(0,r)
                q, c, F2 = run(u,s)
                L, L2 = sum(h[:u]), sum(h[u:s+1])
                X, Y = start-L*A, start-(L-t)*A
                W = start+p*(E-A)
                assert W == P*(g[N]-sum(lam[i][k]*(g[k]-g[i])
                                       for i in range(u,N) for k in range(N+1)))
                assert P*sum(adj[:u]) == -p*(start-b*A)+L*start+t*p*(E-A)
                assert P*sum(adj[u:s+1]) == -q*(X-c*D-Y)+L2*W+T*q*(F2-D)
                I, J = range(u), range(u,s+1)
                def block(U, V):
                    return P*sum(M[i][j] for i in U for j in V)
                assert block(I,I) == p*(2*b-p)
                assert block(J,J) == 2*c*q
                assert block(I,J) == t*q
                trials += 1
    return trials


def deletion():
    trials = 0
    for N in range(2,6):
        for order in permutations(range(1,N)):
            for P in [F(21,10), F(8,3), F(4), F(23)]:
                a = 2/P
                h = [2-a]+[F(2+j%6, 2) for j in range(1,N)]
                # The suffix can even have reverse arcs for this identity.
                suffix = [j-1 for j in order]+[N-1]
                mu, sub = paths(N-1, [(2, [N-1]), (3, suffix)])
                psi = [a] + [(1-a)*b for b in mu]
                lam = [[F(0)]+[a*b for b in mu]] + [[F(0)]+row for row in sub]
                R = P-2*h[0]
                assert R == P*(1-a)**2 > 0
                H, M = hessians(P, h, psi, lam)
                short, minor = hessians(R, h[1:], mu, sub)
                assert not any(M[0])
                assert minor == [row[1:] for row in M[1:]]
                # Compare the entire forms after Z=(1-a)*(X-2G).
                pull = [(-1, -2*(1-a))]+[(j,1) for j in range(N)]+[(-1,1-a)]
                assert H == [[b*c*short[i][j] for j, c in pull] for i, b in pull]
                trials += 1
    return trials


def example():
    P = F(4)
    h = [F(3,2)]
    psi, lam = paths(1, [(1,[1]), (1,[0,1])])
    _, M = hessians(P, h, psi, lam)
    assert not any(map(any, M))
    for scale in [F(1), F(1,2)]:
        # The derivative is clip(x-scale/2,0,scale).
        X, G, k = 2*scale, scale, F(0)
        end = X-h[0]*G
        f0 = scale**2
        u0 = f0-G**2/2
        v0 = G*(X-G)-u0
        I01 = u0-k*((X-G)-(end-k))
        assert end == scale/2
        assert psi[0]*v0 + lam[0][1]*I01 == X**2/(2*P) > 0
    # An extra negative-prefix probe with positive total sum and rank one.
    # This certificate is feasible but deliberately suboptimal.
    h = [F(1)]
    P = F(26,9)
    psi, lam = paths(1, [(2,[1]), (3,[0,1])])
    _, M = hessians(P, h, psi, lam)
    m = [-F(2,5), F(11,15)]
    assert M == [[u*v for v in m] for u in m]
    assert m[0] < 0 < sum(m) and P < 1+2*sum(h)
    G, k = 1-sum(m)/m[0], F(1)
    assert G*m[0]+k*m[1] == 0
    start = P*(psi[0]*G+psi[1]*k)
    end = start-G
    y0, y1 = start-G, end-k
    assert y0 > y1 > 0 and y1 == lam[0][1]*y0

    def primitive(x, cap):
        return (max(0,x)**2-max(0,x-cap)**2)/2

    def value(x):
        return primitive(x,1)+primitive(x-F(7,2),F(5,6))

    def derivative(x):
        return min(1,max(0,x))+min(F(5,6),max(0,x-F(7,2)))

    assert (derivative(start),derivative(end)) == (G,k)
    u0, u1 = value(start)-G**2/2, value(end)-k**2/2
    v0, v1 = G*y0-u0, k*y1-u1
    assert u0-u1 == k*(y0-y1)
    assert v0 >= v1+(G-k)*y1 > 0 and v1 == 0
    assert start**2/(2*P)-value(end) == psi[0]*v0 == F(5,4)
    # The equal-weight certificate gives the sharper benchmark.
    _, sharp = hessians(F(3), h, *paths(1, [(1,[1]), (1,[0,1])]))
    assert sharp == [[F(1,4), -F(1,4)], [-F(1,4), F(1,4)]]
    return 3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Hessian row checks", rank_rows())
    print("Run derivatives and principal blocks", two_runs())
    print("Exact first-site deletions", deletion())
    print("Kernel examples including unit radius", example())
