"""Independent exact checks in the two polynomial quotient rings (SymPy)."""
from functools import lru_cache

from sympy import QQ, groebner, ring, symbols

R, x, y = ring("x,y", QQ)


def interchange(f):
    return f.compose([(x, y), (y, x)])


def check(m):
    M, N = m*(2*m+1), m*(2*m-1)
    z = M + QQ(1, 2)
    gamma = (z-M)*(z-1)/z**2
    # Build the original kernel from successive orthogonal increments.
    P = [R.one, x]
    Z = [R.zero, -R.one]  # recurrence parameter Z_0 set to zero
    for f in [P, Z]:
        for i in range(1, 2*m):
            f.append(((2*i+1)*x*f[-1] - i*f[-2])/(i+1))
    D = [P[i].diff(x) for i in range(2*m+1)]
    kernel = [z*f / (z-f.subs(x, 1).coeff(1)) for f in D]
    q = gamma*sum((kernel[2*i]-kernel[2*i-2])*interchange(kernel[2*m-2*i+1])
                  for i in range(1, m+1))
    kappa = gamma/q.subs([(x, 1), (y, 1)]).coeff(1)
    assert 0 < kappa < 1/z**2

    @lru_cache(None)
    def moment(i, j):
        if i % 2 or j % 2:
            return QQ(0)
        return (QQ(1, i+1)-1/z)*(QQ(1, j+1)-1/z)-kappa

    def det(f, g, squared=False):
        # Termwise divided differences via (X^a-x^a)/(X-x).
        values = {}
        for F, G, sign in [(f, g, 1), (g, f, -1)]:
            for (a, b), c in F.items():
                for (d, e), h in G.items():
                    for i in range(a):
                        for j in range(e):
                            weight = moment(2*i+2, 2*(b+j)) if squared else moment(i, b+j)
                            key = (a-1-i+d, e-1-j)
                            values[key] = values.get(key, 0) + sign*c*h*weight
        return R.from_dict(values)

    def vanishes(f, g, h):
        G = groebner([f.as_expr(), g.as_expr()], *symbols('x y'), order='grevlex', domain=QQ)
        return G.reduce(h.as_expr())[1] == 0

    direct = det(q, interchange(q))
    assert vanishes(q, interchange(q), direct-interchange(direct))
    p = R.from_dict({((i-1)//2, j//2): v for (i, j), v in q.items()})
    B = y*interchange(p)
    lift = [(x, x**2), (y, y**2)]
    assert x*p.compose(lift) == q
    squared = det(p, B, squared=True)
    assert vanishes(p.compose(lift), B.compose(lift), direct-squared.compose(lift))

    # Reconstruct the sparse expansion and the contracted right side of (3).
    A = {(m, 0): QQ(1)}
    for i in range(1, m):
        j = m-i
        h = (z-M)*(z-1)*(4*j+1)/((z-i*(2*i+1))*(z-j*(2*j-1)))
        t = h/(z-(j+1)*(2*j+1))
        A[i, j] = h
        for l in range(j+1, m):
            A[i, l] = -(4*l+1)*t
        A[i, m] = 2*m*t
    e = P[:2*m:2] + [D[2*m-1]/(2*m)]
    assert q == sum(c*D[2*i]*interchange(e[j]) for (i, j), c in A.items())
    r = 1-x**2
    T = [i*(x*Z[i]-Z[i-1]) for i in range(2*m+1)]
    K = [-r*Z[2*l]-x/z for l in range(m)] + [(T[2*m-1]+x*(1-N/z))/(2*m)]

    @lru_cache(None)
    def transfer(k, j):
        C = k*(2*k+1)
        if j == m:
            f = (C*(1-N/z)+D[2*k]*T[2*m-1])/(2*m)
        elif j <= k:
            f = T[2*k]*e[j]+1-C/z
        else:
            f = -r*D[2*k]*Z[2*j]-C/z
        return interchange(f)

    value = -gamma*(interchange(q.subs(x, 1))-x*q.subs(y, 1))
    for (i, j), c in A.items():
        U = T[2*i]+1-i*(2*i+1)/z
        for (k, l), h in A.items():
            value += c*h*(U*e[l]-D[2*i]*K[l])*transfer(k, j)
    assert vanishes(q, interchange(q), r*(1-y**2)*direct-value)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    for m in range(2, 9):
        check(m)
        print('PASS both determinant comparisons and path exchange at m =', m)
