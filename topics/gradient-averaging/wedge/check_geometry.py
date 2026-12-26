"""Exact search for a failure of the geometric bound in the larger-pair case."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def add(u, v):
    return (u[0]+v[0], u[1]+v[1])


def mul(t, u):
    return (t*u[0], t*u[1])


def dot(u, v):
    return u[0]*v[0] + u[1]*v[1]


def parameters(n):
    # All A,C in [-4,4]^2 on grid 1/n, with a<1<b, H>0, equal norms.
    circles = defaultdict(list)
    for ib, ij in product(range(n+1, 4*n+1), range(-4*n, 4*n+1)):
        circles[ib*ib+ij*ij].append((ib, ij))
    for ia, ih in product(range(-4*n, n), range(1, 4*n+1)):
        for ib, ij in circles[ia*ia+ih*ih]:
            a, H, b, J = (F(x,n) for x in (ia,ih,ib,ij))
            p = (1-a)/H
            if b+p*J <= 1:
                continue
            c = a*(1-b)-J*H
            if c <= 0:
                continue
            t = (b-1)/c
            if t > 1:
                continue
            for T in (F(1), F(3,2), F(2)):
                if (1+t)*a + T < 0 or t*(a*a+H*H-a) < (1+T)*(1-a):
                    continue
                yield (a,H), (b,J), p, t, T


def search(n=10):
    k = (F(1), F(0))
    zero = (F(0), F(0))
    count = geometries = realizations = 0
    for A, C, p, t, T in parameters(n):
        u, v = (1, p), (-p, 1)
        delta = dot(C, u)-1
        W, K = dot(A, v), -dot(C, v)
        z = t*W/p-2
        assert 0 < p*p <= t <= 1 and z >= 0
        assert K/p == 1+(1+t)*delta/(p*p*(1+z))
        assert W*W == K*K+2*delta+delta*delta
        assert delta/(p*p) > F(1,4)+z/2
        geometries += 1
        for r, m in product((F(1), F(5,2)), (2, 4)):
            h = ([r-1] if r > 1 else []) + [F(2)]*m + [1+t,T]
            g = ([A] if r > 1 else []) + [C if j%2 else A for j in range(m+1)] + [k,k]
            D = 1 + 2*sum(h)
            # Maximize the concave difference 2 D f_N - |x_0|^2 over
            # the full triple-tie line Y = length*u, including invalid data.
            length = (D - r - 2*m - m*delta)/dot(u,u)
            Y = mul(length,u)
            start = add(Y, add(mul(r,A), mul(m,add(A,C))))
            x = [start]
            for step, gradient in zip(h, g):
                x.append(add(x[-1], mul(-step, gradient)))
            y = [add(xi, mul(-1, gi)) for xi, gi in zip(x,g)]
            assert y[-3] == Y and dot(u,start) == D
            fN = dot(k, y[-1]) + F(1,2)
            remainder = D*(2*m*delta-2*t*p*W+(1+2*T)*p*p)/(1+p*p)
            assert dot(start,start)-2*D*fN >= remainder > 0
            count += 1
            # Require all primal interpolation slacks, suffix signs, positive
            # lifted values and the reverse tie. No dual feasibility assumed.
            V = delta*length
            slack = {A:0, C:V, k:0, zero:0}
            if V <= 0 or min(xi[0] for xi in x) < x[-1][0]:
                continue
            for yi, gi in zip(y,g):
                own = dot(gi,yi)-slack[gi]
                if own <= 0 or any(own < dot(other,yi)-shift
                                   for other,shift in slack.items()):
                    break
            else:
                assert dot(C,y[-2])-V == dot(k,y[-2])
                assert dot(C,y[-1])-V < dot(k,y[-1])
                realizations += 1
    return geometries, count, realizations


if __name__ == '__main__':
    print("Geometries, benchmark checks, interpolable maximizers on tie line", search())
