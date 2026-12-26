"""Rebuild scalar dual Hessians on runs from sitewise flows. Python 3.10+."""
from fractions import Fraction as F
from itertools import product


def hessian(labels, hs, sources, arcs, D, transform=None):
    # Route unbalanced sites within their own labels. A single earlier site
    # absorbs all imbalances in its label and balance there follows by summing.
    N = len(hs)
    m = max(labels) + 1
    assert len(labels) == N + 1
    flow = [(-1, site, amount) for site, amount in sources] + list(arcs)
    imbalance = [F(0)] * N + [F(-1)]
    for i, j, f in flow:
        assert f >= 0 and i != N and j >= 0
        if i >= 0:
            imbalance[i] -= f
        imbalance[j] += f
    for c in range(m):
        sites = [i for i, g in enumerate(labels) if g == c]
        assert sum(imbalance[i] for i in sites) == 0
        for i in sites[1:]:
            f = imbalance[i]
            if f:
                u, v = (i, sites[0]) if f > 0 else (sites[0], i)
                assert u != N
                flow.append((u, v, abs(f)))

    def form(z):
        gradients = transform(z) if transform else z
        g = [gradients[c] for c in labels]
        x = D * sum(g[i]*amount for i, amount in sources)
        u = x*x/(2*D) - g[-1]*g[-1]*F(1, 2)
        y = []
        for i, gi in enumerate(g):
            y.append(x - gi)
            if i < N:
                x -= hs[i]*gi
        y.append(F(0))  # index -1 is the minimizer
        return u + sum(f*g[j]*(y[i]-y[j]) for i, j, f in flow)

    basis = [[F(i == j) for i in range(m)] for j in range(m)]
    diag = [form(e) for e in basis]
    return [[form([a+b for a, b in zip(e, f)]) - diag[i] - diag[j]
             for j, f in enumerate(basis)] for i, e in enumerate(basis)]


def strict_and_first_row():
    # A,A,C,C,k,k,k. C gets no injection for the noncontact row.
    count = 0
    for t, u, r, v, w, s, i, j in product([0, F(2, 3), 1], [0, 1],
                                           [0, F(1, 7)], [F(2, 7)],
                                           [0, F(1, 7)], [0, F(1, 9)],
                                           [2, 3], [4, 5]):
        a, D = F(3, 7), F(20, 3)
        l = r + v - w
        z = a + r + s - l
        h = [F(5, 3), 1+t, F(7, 5), 1+u, F(3, 2), 2]
        p, q = sum(h[:2]), sum(h[2:4])
        L, W = 1+sum(h[2:i]), 1+sum(h[4:j])
        arcs = [(1, 2, l), (i, 0, r), (1, 4, z),
                (4, 0, s), (3, 4, v), (j, 2, w)]
        M = hessian([0, 0, 1, 1, 2, 2, 2], h, [(0, a), (6, 1-a)], arcs, D)
        assert M[1] == [l*t-r*L-s*q, 2*(r*L+v*(q-u)-w*q),
                        q*(1+w+s)-v*(q-u)-w*W]
        # Reuse the schedule with injections at all labels, with A linked
        # only to k. This tests the first row and the mixed A,C coefficient.
        b = F(3, 10)
        arcs = [(1, 4, a+r), (j, 0, r), (3, 4, b+w), (4, 2, w)]
        M = hessian([0, 0, 1, 1, 2, 2, 2], h, [(0, a), (2, b), (6, 1-a-b)], arcs, D)
        assert M[0][0] == 2*(a*(p-t)-r*t) - D*a*a
        # When a reverse k -> A arc starts after C, a cross term appears.
        assert M[0][1] == b*(p-D*a) - r*q
        count += 1
    return count


def alternating_large():
    count = reduced = 0
    for m, t, T, to_c, start in product(range(1, 9), [0, F(2, 3), 1],
                                         [F(5, 2), 4], [False, True], [0, 1]):
        a, beta, D, rho = F(2, 5), F(3, 5), F(10, 3), F(1, 6)
        r, R = F(5, 2), F(5, 2) + 2*m
        k0 = m+2
        labels = [0]+[j % 2 for j in range(m+1)]+[2, 2, 2]
        h = [r-1]+[2]*m+[1+t, F(3, 2), T-F(3, 2)]
        # A through C to k, or direct to k from A. Add internal cycles.
        arcs = [(m+1, k0, a+rho), (k0+start, 2 if to_c else 1, rho)]
        delta = (a+rho)*(m%2) - rho*to_c
        if delta:
            arcs.append((1, 2, delta) if delta > 0 else (2, 1, -delta))
        arcs.extend([(m, m+1, 1), (m+1, m, 1)])
        N = len(h)
        M = hessian(labels, h, [(0, a), (N, beta)], arcs, D,
                    lambda z: (z[0]+z[1], z[0]-z[1], z[2]))
        c_k = (M[0][2]-M[1][2])/2
        assert c_k == m*beta + (m%2)*t*(1+rho) - rho*to_c*(1+start*h[k0])
        count += 1
        if m%2 == 0 and to_c and not start:
            s, P, x = a/beta, rho/beta, D*a
            expected = [2*R*s-2*t*P-s*x, 2*r*s+2*t*P-s*x,
                        R-x+t*(1+s+P)-P, r-x+t*(1+s+P)+P,
                        (1+s)*(1+2*T)+2*P-x/s]
            assert [M[i][j]/beta for i, j in [(0,0),(1,1),(0,2),(1,2),(2,2)]] == expected
            reduced += 1
    return count, reduced


def alternating_all():
    count = 0
    for m, n, first in product(range(2, 13, 2), range(1, 8), [0, 2]):
        # Start at A or k and switch partners only at the common label.
        labels = [first] + [first if j%2 == 0 else 1 for j in range(m+1)]
        labels.extend(2-first if j%2 else first for j in range(1,n+1))
        if labels[-1] != 2:
            continue
        h = [F(7, 5)] + [2]*(m+n)
        a = F(1, 5)
        arcs = [(labels.index(0), labels.index(2), a)]
        # C only exchanges at first alternating pair. Use directed cycles.
        for j in range(2,m+1,2):
            arcs.extend([(j-1, j, F(1, 7)), (j, m+1, F(1, 7)),
                         (m+1, j-1, F(1, 7))])
        M = hessian(labels, h, [(labels.index(0), a), (len(h), 1-a)], arcs, F(7,2))
        assert sum(M[1])-M[1][1] == m
        count += 1
    return count


def blocks():
    count = 0
    for m, D in product(range(1, 8), [F(3, 5), F(7, 3)]):
        labels = [j//2 for j in range(2*m+2)]
        hs = [F(1+(j*3)%7, 3) for j in range(2*m+1)]
        sources = [(2*j, F(1, m+1)) for j in range(m+1)]
        arcs = [(2*j+i, 2*m, F(i+1,3*(m+1))) for j in range(m) for i in [0, 1]]
        # Add a circulation inside each earlier run.
        for j in range(m):
            arcs += [(2*j,2*j+1,F(1,5)), (2*j+1,2*j,F(1,5))]
        M = hessian(labels, hs, sources, arcs, D, lambda z: [u+z[-1] for u in z[:-1]]+[z[-1]])
        q, shift = D, F(0)
        for i in range(m):
            H, R, psi = sum(hs[2*i:2*i+2]), 1+F(2,3)*hs[2*i], sources[i][1]
            a = 2*R-q*psi
            assert M[0][0] == a*psi
            assert all(M[0][j-i] == (H-q*psi)*sources[j][1] for j in range(i+1,m))
            assert M[0][-1] == H-q*psi + psi*(R-shift)
            if i == m-1:
                count += 1
                break
            # Perform a direct Schur complement with no run variables.
            assert a
            M = [[M[j][k] - M[0][j]*M[0][k]/M[0][0] for k in range(1,len(M))]
                 for j in range(1,len(M))]
            q, shift = q+(q*psi-H)**2/(a*psi), R-H-(2*R-H)*(R-shift)/a
            count += 1
    return count


if __name__ == '__main__':
    print("First and strict rows", strict_and_first_row())
    print("Larger pair and five-entry cases", alternating_large())
    print("Three equal norms", alternating_all())
    print("Block pivots", blocks())
