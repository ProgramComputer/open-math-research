"""Independent finite checks of the degree recurrence, with exact arithmetic.
Uses only the Python standard library. Run with assertions enabled.
"""
from fractions import Fraction as F
from math import comb


# Work in Q[w]/(f) at a real root w in [lo, hi]. Every inverse used below
# has a checked Bezout identity. Irreducibility and root uniqueness are
# unnecessary. Positivity is checked over the whole final rational interval.
def strip(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def subtract(p, q):
    v = list(p) + [0] * max(0, len(q)-len(p))
    for i, a in enumerate(q):
        v[i] -= a
    return strip(v)


def multiply(p, q):
    v = [0] * (len(p)+len(q))
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    v[i+j] += a*b
    return strip(v)


def divide(p, q):
    v, r = [], list(p)
    while len(r) >= len(q):
        d = len(r)-len(q)
        if not v:
            v = [0]*(d+1)
        v[d] = F(r[-1], q[-1])
        r = subtract(r, [0]*d + [v[d]*b for b in q])
    return v, r


def coeff(x):
    if isinstance(x, Algebraic):
        return x.p
    return [F(x)] if x else []


class Algebraic:
    def __init__(self, p):
        self.p = strip(list(p)) if len(p) < len(modulus) else divide(p, modulus)[1]

    def __bool__(self):
        return bool(self.p)

    def __eq__(self, y):
        return self.p == coeff(y)

    def __neg__(self):
        return Algebraic([-v for v in self.p])

    def __sub__(self, y):
        return Algebraic(subtract(self.p, coeff(y)))

    def __rsub__(self, y):
        return Algebraic(subtract(coeff(y), self.p))

    def __add__(self, y):
        return self-(-y)

    __radd__ = __add__

    def __mul__(self, y):
        return Algebraic(multiply(self.p, coeff(y)))

    __rmul__ = __mul__

    def inverse(self):
        x, y, a, b = modulus, self.p, [], [1]
        while y:
            q, r = divide(x, y)
            x, y, a, b = y, r, b, subtract(a, multiply(b, q))
        assert len(x) == 1
        result = Algebraic([F(v, x[0]) for v in a])
        assert result*self == 1
        return result

    def __truediv__(self, y):
        return self * (y.inverse() if isinstance(y, Algebraic) else F(1, y))

    def __rtruediv__(self, y):
        return self.inverse()*y


def root(f, left, right):
    global modulus, lo, hi
    modulus = f
    lo, hi = F(left), F(right)
    def value(x):
        return sum(c*x**i for i, c in enumerate(f))
    assert 0 < lo < hi and value(lo) < 0 < value(hi)
    for _ in range(200):
        mid = (lo+hi)/2
        if value(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert value(lo) <= 0 <= value(hi)
    return Algebraic([0, 1])


def positive(x):
    assert sum(v*(lo if v >= 0 else hi)**i for i, v in enumerate(coeff(x))) > 0


def tr(A):
    return [list(col) for col in zip(*A)]


def prod(*args):
    A = args[0]
    for B in args[1:]:
        assert len(A[0]) == len(B)
        cols = tr(B)
        A = [[sum(x*y for x, y in zip(row, col) if x and y)
              for col in cols] for row in A]
    return A


def minus(A, B):
    assert len(A) == len(B) and len(A[0]) == len(B[0])
    return [[v-w for v, w in zip(a,b)] for a,b in zip(A,B)]


def solve(A, B=None, definite=False):
    # Gauss-Jordan elimination. For a symmetric matrix checked positive,
    # no row exchanges, and each successive Schur pivot must be positive.
    n = len(A)
    if B is None:
        B = [[int(i == j) for i in range(n)] for j in range(n)]
    if definite:
        assert tr(A) == A
    rows = [list(a)+list(b) for a,b in zip(A,B)]
    for j in range(n):
        if definite:
            positive(rows[j][j])
        else:
            i = next(i for i in range(j,n) if rows[i][j])
            rows[j], rows[i] = rows[i], rows[j]
        pivot = F(1)/rows[j][j]
        rows[j] = [x*pivot for x in rows[j]]
        for i in range(n):
            c = rows[i][j]
            if i != j and c:
                rows[i] = [x-c*y if y else x for x,y in zip(rows[i], rows[j])]
    ans = [row[n:] for row in rows]
    assert prod(A, ans) == B
    return ans


def vector(A, b):
    return [r[0] for r in solve(A, [[v] for v in b])]


def monomials(d):
    return [(i, d-i) for i in range(d+1)]


def through(d):
    return [ij for degree in range(d+1) for ij in monomials(degree)]


def check(n, den, f, left, right, e=F(0), failure=None):
    t = F(1,den)
    z = root(f, left, right)/den
    a, b = 1/z, t/z
    positive(z - (n+1)*(n+2)//2)
    odd_equal = n%2 and den == 1
    m = n if odd_equal else n+1
    r = n+m-2
    # Raw residual moments from the area and two opposite-edge averages.
    M = {(i,j): (F(1,(i+1)*(j+1))-a/(j+1)-b/(i+1)
                 if i%2 == j%2 == 0 else 0) for i,j in through(2*n)}
    def gram(X,Y):
        return [[M[i+k,j+l] for k,l in Y] for i,j in X]

    # Compute q from the null equations, with value one at (1,1).
    V = [ij for ij in through(n) if ij[0]%2 == n%2 and ij[1]%2 == 0]
    Q = dict(zip(V, vector(gram(V[:-1], V)+[[1]*len(V)], [0]*(len(V)-1)+[1])))
    assert Q[n,0]

    def mu(h, i):
        return F(1,i+1)-h if i%2 == 0 else 0

    # Compute each univariate orthogonal polynomial by a linear solve.
    def orth(h, d):
        rows = [[mu(h,i+j) for i in range(d+1)] for j in range(d)]
        return vector(rows+[[1]*(d+1)], [0]*d+[1])

    if odd_equal:
        B = {(j,i): v for (i,j),v in Q.items()}
    elif n%2:
        U = [(j,i) for i,j in V]
        G = [[mu(a,i+k)*mu(b,j+l) for k,l in U] for i,j in U]
        R = dict(zip(U,vector(G,[1]*len(U))))
        w = 1-a*b*sum(R.values())
        positive(w)
        B = {(0,j): w*v for j,v in enumerate(orth(b,n+1))}
        for (i,j),v in R.items():
            B[i,j+1] = B.get((i,j+1),0)+a*b*v
    else:
        B = {(0,j): v for j,v in enumerate(orth(b,n+1))}
        for p, weight in [(1,1-e),(3,e)]:
            if weight:
                for i,v in enumerate(orth(a,n+1-p)):
                    for j,w in enumerate(orth(b,p)):
                        B[i,j] = B.get((i,j),0)-weight*v*w
    assert B[0,m]
    for P in (Q,B):
        assert all(sum(ij)%2 == max(map(sum,P))%2 for ij,v in P.items() if v)

    def row(P, d, i):
        return [P.get((j-i,d-(j-i)),0) for j in range(size+1)]

    def lower(P, d, i):
        return sum(v*M[i+k,size-d-i+l] for (k,l),v in P.items()
                   if k+l < d and v)

    # Construct an independent extension of the moment sequence. For each
    # higher degree impose all shifts of Q and the first n shifts of B.
    # Verify every relation, including redundant ones, to degree 2r.
    for size in range(n,2*r+1):
        constraints = [(P,d,i) for P,d in [(Q,n),(B,m)]
                       for i in range(size-d+1)]
        if size > 2*n:
            square = constraints[:size+1]
            v = vector([row(*c) for c in square], [-lower(*c) for c in square])
            M.update(zip(monomials(size),v))
        for P,d,i in constraints:
            assert not sum(v*M[i+k,size-d-i+l] for (k,l),v in P.items() if v)
    assert all(not v for (i,j),v in M.items() if i%2 or j%2)
    size = r
    equations = [row(P,d,i) for P,d in [(Q,n),(B,m)] for i in range(r-d+1)]
    h = vector(equations+[[int(i == n-1) for i in range(r+1)]], [0]*r+[1])

    def R(d):
        return [[h[i+j] for j in range(d+1)] for i in range(r-d+1)]

    # Direct Schur complements of the extended moment matrix, with a
    # rectangular quotient basis whose independence is checked below.
    def direct(d):
        L = [(i,j) for i,j in through(d-1) if i<n and j<m]
        X = monomials(d)
        G = gram(X,L)
        return minus(gram(X,X),prod(G,solve(gram(L,L), tr(G), definite=True)))

    # Separately compute the analytic initial blocks and their inverses.
    def initial(d):
        def c(i):
            return (i+1)*(i+2)//2
        def ell(i,h):
            return F(comb(2*i,i),2**i)*(1-h*c(i-2))
        def u(i,h):
            return (2*i+1)/((1-h*c(i-2))*(1-h*c(i)))
        H = [[0]*(d+1) for _ in range(d+1)]
        P = [[0]*(d+1) for _ in range(d+1)]
        for p in [0,1]:
            I = range(p,d+1,2)
            K = sum(u(i,a)*u(j,b) for i,j in through(d-1)
                    if i%2 == p and j%2 == (d-p)%2)
            s = 1/(a*b)-K
            positive(s)
            v = {i: 1/(ell(i,a)*ell(d-i,b)) for i in I}
            D = {i: u(i,a)*u(d-i,b)/(v[i]*v[i]) for i in I}
            g = s-sum(D[i]*v[i]*v[i] for i in I)
            if g:
                positive(g)
            else:
                assert d == n and (p == n%2 or odd_equal)
            for i in I:
                for j in I:
                    H[i][j] = (i==j)/D[i]-v[i]*v[j]/s
                    P[i][j] = D[i]*(i==j)+(D[i]*v[i]*v[j]*D[j]/g if g else 0)
        assert H == direct(d)
        assert prod(H,P,H) == H
        return prod(R(d),P,tr(R(d)))

    # No recurrence in this reference computation of the dual metrics.
    def actual(d):
        H = direct(d)
        ids = [i for i,j in monomials(d) if i<n and j<m]
        T = solve([[row[i] for i in ids] for row in R(d)])
        W = prod(tr(T),[[H[i][j] for j in ids] for i in ids],T)
        assert prod(tr(R(d)),W,R(d)) == H
        return W

    prev, cur = initial(n-1), initial(n)
    if m == n:
        assert solve(prev,definite=True) == actual(n-1)
    W = solve(cur,definite=True)
    assert W == actual(n)
    for k in range(r-n,0,-1):
        skew = [[prev[i+1][j]-prev[i][j+1] for j in range(k+1)] for i in range(k+1)]
        delta = prod(W,skew,W)
        # Solve the equations on the upper triangle and reflect.
        U = [[0]*k for _ in range(k)]
        for i in range(k):
            for j in range(i,k):
                x = delta[i][j+1]
                if i and j+1<k:
                    x += U[i-1][j+1]
                U[i][j] = U[j][i] = x
        d = r-k+1
        assert U == actual(d)
        if failure and d == failure[0]:
            # This auxiliary choice fails despite earlier positive layers.
            positive(-U[-1][-1]-F(1,failure[1]))
            print(f'PASS n={n}, t={t}, e={e}, positive through degree {d-1}, '
                  f'last diagonal of W_{k-1} < -1/{failure[1]}', flush=True)
            return
        prev, cur, W = cur, solve(U,definite=True), U
    assert failure is None
    print(f'PASS n={n}, t={t}, e={e}, {n*m} basis monomials, '
          f'{r-n} recurrence steps, moments to degree {2*r}',flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # The listed f and intervals only propose z through w=den*z.
    # Null equations and positive pivots check the maximizing property.
    check(2,1,[2,-8,1],7,8)
    check(2,2,[-36,106,-21,1],13,14)
    check(3,1,[6,-12,1],11,12)
    check(3,2,[-156,258,-33,1],21,22)
    check(4,1,[-72,189,-28,1],17,18,F(1,8))
    check(4,2,[-6480,17208,-10818,1415,-66,1],31,32,F(1,16))
    check(5,1,[-6480,14643,-7632,1064,-56,1],22,23)
    check(5,2,[-41040,73872,-27666,2623,-90,1],43,44)
    check(6,1,[1080,-2532,857,-56,1],30,31)
    check(6,2,[-5443200,13626720,-9811296,2369528,-209358,8295,-150,1],57,58,F(1,24))
    check(4,1,[-72,189,-28,1],17,18,F(1,2),failure=(6,400000))
    check(6,1,[1080,-2532,857,-56,1],30,31,F(4,9),failure=(9,50000000))
