"""Exact independent checks for the dual review. Run with Python 3.10+ and assertions."""
from fractions import Fraction as F
from itertools import combinations, permutations

if not __debug__:
    raise RuntimeError("Run without -O to enable all checks.")

STAR = -1


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def probes(n):
    # Homogeneous quadratic forms agree for every vector if they agree at these probes.
    basis = [tuple(F(i == j) for i in range(n)) for j in range(n)]
    yield from basis
    for a, b in combinations(basis, 2):
        yield tuple(x + y for x, y in zip(a, b))


def sites(h, v):
    x, *g = v
    y = {}
    for i, gi in enumerate(g):
        y[i] = x - gi
        if i < len(h):
            x -= h[i] * gi
    y[STAR] = F(0)
    return x, dict(enumerate(g)) | {STAR: F(0)}, y


def flow_value(flow, g, y):
    return sum(w * g[j] * (y[i] - y[j]) for (i, j), w in flow.items())


def form(h, U, flow, v):
    _, g, y = sites(h, v)
    return U * v[0]**2 - v[-1]**2 / 2 + flow_value(flow, g, y)


def net(flow, i):
    return sum(w * (int(k == i) - int(j == i)) for (j, k), w in flow.items())


def shorten(h, flow):
    n = len(h)
    t = sum(w for (i, j), w in flow.items() if j == n)
    b = {i: flow[i, n] / t for i in range(STAR, n)}
    hist = {(i, j): flow[i, j] + b[i] * flow[n, j]
            for i, j in permutations(range(STAR, n), 2)}
    assert sum(b.values()) == 1 and all(net(hist, i) == b[i] for i in range(n))
    return t, b, hist


def full_check(h, U, flow):
    n = len(h)
    assert all(net(flow, i) == int(i == n) - int(i == STAR) for i in range(STAR, n+1))
    t, b, hist = shorten(h, flow)
    u = {i: F(i+1, 3*i+8) for i in range(STAR, n+1)}
    total = 0
    for v in probes(n+2):
        x, g, y = sites(h, v)
        x0, k = v[0], v[-1]
        Q = form(h, U, flow, v)
        I = {(i, j): u[i] - u[j] - g[j]*(y[i]-y[j]) for i in u for j in u}
        assert Q + sum(w*I[ij] for ij, w in flow.items()) == U*x0*x0 - u[n] - k*k/2
        p = {i: sum(flow[i, j]*(g[j]-g[i]) for j in u if j != i) for i in u}
        q = {i: sum(flow[j, i]*(y[i]-y[j]) for j in u if j != i) for i in u}
        for i in u:
            assert p[i]*q[i] == sum(flow[l, i]*flow[i, j]*(I[l, j]-I[l, i]-I[i, j])
                                    for l in u if l != i for j in u if j != i)
        assert sum(q[i] for i in range(n+1)) == y[n]+sum(flow[i, STAR]*y[i] for i in range(n+1))
        assert sum(u[i]*p[i]+q[i]*g[i]*g[i] for i in u) == (
            u[n]*k+sum(w*I[i, j]*g[j] for (i, j), w in flow.items()))
        # Differentiate the original quadratic by exact symmetric differences.
        predicted = [2*U*x0 - sum(flow[STAR, i]*g[i] for i in range(n+1))]
        for i in range(n+1):
            tail = h[i]*(k - sum(p[j] for j in range(i+1, n+1))) if i < n else 0
            predicted.append(tail - p[i] - q[i])
        for j, expected in enumerate(predicted):
            lo, hi = list(v), list(v)
            lo[j] -= 1
            hi[j] += 1
            assert (form(h, U, flow, hi)-form(h, U, flow, lo))/2 == expected
        bar = sum(b[i]*y[i] for i in b)
        reduced = U*x0*x0 - k*k/2 + flow_value(hist, g, y) + k*(bar-y[n])
        assert reduced-Q == -p[n]*q[n]/t
        assert reduced == U*x0*x0 + flow_value(hist, g, y) - (x-bar)**2/2 + (k-x+bar)**2/2
        total += 1
    return total


def test_cuts(h, U, flow):
    n = len(h)
    _, b, hist = shorten(h, flow)
    count = 0
    for r, step in enumerate(h):
        if step < 1:
            continue
        D = 1+sum(h[:r])
        t = step-1
        P = range(r+1)
        R = range(r+1, n)
        T = sum(h[r+1:])
        A = b[STAR]+sum(b[i] for i in P)
        m = sum(b[i]*(D-1-sum(h[:i])) for i in P)
        y0 = [D-1-sum(h[:i]) for i in P]
        x, g, y = sites(h, [D]+[F(i <= r) for i in range(n)])
        assert x-sum(b[i]*y[i] for i in b) == -A*t-m
        loss = m+sum(hist[i, j]*y0[i] for i in P for j in [STAR, *R])
        loss += t*sum(hist[i, j] for i in R for j in P)
        assert flow_value(hist, g, y) == -loss
        # Exact scalar crossing, with history-only multipliers.
        c = t/(1+2*T)
        x, g, y = sites(h, [D]+[F(1)]*(r+1)+[-c]*(n-r))
        vals = {i: g[i]*y[i] for i in g}
        I = {(i,j): (g[i]-g[j])*y[i] for i in g for j in g}
        assert min(I.values()) >= 0
        assert vals[n]+c*c/2 == t*c/2
        error = x-sum(b[i]*y[i] for i in b)
        M = sum(b[j]*(1+sum(h[r+1:j])) for j in R)
        assert error+c == -(A*t+m-c*(T+1-M))
        Q = U*D*D+flow_value(hist, g, y)-error**2/2
        assert U*D*D-t*c/2 == Q+sum(w*I[ij] for ij,w in hist.items())+(1+c)*m+(error+c)**2/2
        count += 1
    return count


def test_flows():
    count = cuts = 0
    for n in range(1, 7):
        h = [F(1, 3), F(1), F(7, 4), F(5), F(2, 7), F(9, 5)][:n]
        flow = {ij: F(0) for ij in permutations(range(STAR, n+1), 2)}
        # Mix direct and multi-hop traffic. Add cycles through the minimizer
        # and endpoint, so the proof cannot silently assume a reduced flow.
        for i in range(STAR, n):
            flow[i, i+1] += F(2, 5)
        flow[STAR, n] += F(3, 5)
        for i, j in combinations(range(STAR, n+1), 2):
            flow[i, j] += F(i+2, j+7)
            flow[j, i] += F(i+2, j+7)
        count += full_check(h, F(5, 21), flow)
        cuts += test_cuts(h, F(5, 21), flow)
    return count, cuts


def test_one_step():
    # At h=1 the kernel condition p_N+q_N=0 need not imply p_N=q_N=0.
    h = [F(1)]
    flow = {ij: F(ij in [(STAR, 1), (0, 1), (1, 0)])
            for ij in permutations(range(STAR, 2), 2)}
    for x, g, k in probes(3):
        assert form(h, F(1, 6), flow, (x, g, k)) == (x-3*k)**2/6
    v = (F(0), F(1), F(0))
    _, g, y = sites(h, v)
    assert form(h, F(1, 6), flow, v) == 0
    assert (g[0]-g[1], y[1]-y[0]+y[1]-y[STAR]) == (1, -1)
    t, b, hist = shorten(h, flow)
    assert (t, b[STAR], b[0], hist[STAR, 0]) == (2, F(1, 2), F(1, 2), F(1, 2))
    # History certificates for d>0, d=0, and a=0 respectively.
    for x, g in probes(2):
        for step, U, a, target in [
            (F(1), F(1, 6), F(1, 2), (x-3*g)**2/24),
            (F(3, 2), F(1, 8), F(1, 2), F(0)),
            (F(2), F(1, 2), F(0), (x-g)**2/2)]:
            y = x-g
            assert U*x*x - (1-a)*g*y - (x-step*g-(1-a)*y)**2/2 == target


def test_two_step():
    # A nontrivial C dual and endpoint certificate at the affine optimum.
    h = (F(7, 8), F(7, 4))
    C, p = F(2, 15), F(2, 5)
    U = (1-p)*C
    assert U == p*p/2 == 1/(2+4*sum(h))
    L = {(STAR, 0): F(7, 30), (STAR, 1): F(23, 30),
         (0, 1): F(1, 2), (1, 0): F(4, 15)}
    beta = [net(L, i) for i in range(2)]
    assert beta == [0, 1]
    H = [(1-p)*(beta[i]+h[i]*sum(beta[i+1:])+L[STAR, i]/p) for i in range(2)]
    assert tuple(H) == h
    for v in probes(3):
        x, g, y = sites(h, v)
        source = sum(L[STAR, i]*g[i] for i in range(2))
        J = F(79, 480)*(g[0]-g[1])**2
        D = flow_value(L, g, y)
        assert C*v[0]**2+D == C*(v[0]-source/(2*C))**2+J
        assert U*v[0]**2+(1-p)*D-(x-(1-p)*y[1])**2/2 == (1-p)*J
    # The constant gradient history realizes C, with u_i = g_i y_i.
    c = F(4, 15)
    _, g, y = sites(h, [F(1), c, c])
    assert min(g[i]*y[i] for i in range(2)) == C
    assert all((g[i]-g[j])*y[i] >= 0 for i in y for j in y)
    # In a weighted plane the shifted optimal history has rational data.
    rho = p/(C+p)
    rows = [sites(h, [F(1), c, c, F(0)]), sites(h, [F(1), F(0), F(0), p])]
    def product(i, j, vector):
        return dot([rho, 1-rho], [row[1][i]*row[vector][j] for row in rows])
    for i in range(STAR, 3):
        assert all(product(i, i, 2) >= product(j, i, 2) for j in range(STAR, 3))
    assert product(2, 2, 2)+product(2, 2, 1)/2 == U
    assert all(product(2, i, 1) == 0 for i in range(2))


if __name__ == "__main__":
    print("Full quadratic probes and prefix tests", test_flows())
    test_one_step()
    test_two_step()
    print("Terminal kernel distinction and exact output certificates passed.")
