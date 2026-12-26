"""Exact substitution tests for both orders of the projected mixed sums."""

from fractions import Fraction as F


def C(i):
    return (2*i+1)*(i+1)


def check(m, t, delta, x, w, r, v, i):
    # Choose arbitrary rational entries in the projection table. These are
    # algebraic checks, so neither a spectral equation nor a node is needed.
    assert x*x+w*w == r*r+v*v == 1
    j = m-i
    M, N, k = C(m), 2*m+1, 2*j+1
    z, d = M+delta, (1-t)*M+delta
    p, f = F(i, i+3), -F(j, j+1)
    h1, q1, h2, q2 = F(1,3), F(1-i,7), F(1+j,6), F(-2,9)
    H, Hp, D = F(i,5), F(-j,6), F(i-j,12)
    X, Mf = F(54,55), F(-12,5)

    # W on the column state, using (3) of projection.md.
    def W(a, b, alpha):
        h, q = a*h1+b*h2, a*q1+b*q2
        return (x*w*q+w*w*h)/k + alpha*h/(z-alpha*C(j))

    def projected(alpha, alpha_row, mixed):
        coefficient = delta*(z-t)*(4*j+1)/((z-alpha_row*C(i))*(z-alpha*C(j-1)))
        return x*t/delta*coefficient*mixed

    def g(i):
        return M-C(i)

    def lifted(alpha, alpha_row, mixed):
        K = F((M+6)*(4*j+1),g(i)*g(j-1))
        return ((z-t)/(M+6) * K * g(i)/(z-alpha_row*C(i))
                * g(j-1)/(z-alpha*C(j-1)) * mixed)

    # A non-unit pair avoids irrational square roots. Divide every
    # quadratic in the pair by its norm squared.
    a1, a2 = N*(x*q1+w*h1)/k, N*(x*q2+w*h2)/k
    b1, b2 = a1+N*h1/(w*g(j)), a2+N*h2/(w*g(j))
    c, s = t*x, d*w/N
    square = c*c+s*s
    beta = (c*p-s*f)/square
    direct = projected(t, 1, H*W(-beta*d,beta*t*x*N/w,t)
                       + X*N*N*D*W(t*x*x/square,x*d*w/(N*square),t))

    def quad(U, V, B):
        return (t*H*(c*p-s*f)*(c*B-s*x*a1)+X*D*N*w*x*c*(c*U+s*V))/square
    omega = g(j)/(z/t-C(j))
    rebuilt = lifted(t, 1, (1-omega)*quad(a1,a2,x*a2-h1)+omega*quad(b1,b2,x*b2))
    assert direct == rebuilt

    # The vertical coordinate moves into the row in the second order.
    c, s = t*r, d*v/N
    square = c*c+s*s
    J = (t*r*r*H+r*d*v/N*Hp)/square
    direct = projected(1,t,J*W(-p*x*Mf,p*X*N/w,1)+N*N*D*W(1,0,1))
    omega = g(j)/(z-C(j))
    A, B = a1+omega*(b1-a1), a2+omega*(b2-a2)
    rebuilt = lifted(1,t,x*(p*(X*B-x*w*Mf*A/N)*c*(c*H+s*Hp)/square+t*D*N*w*A))
    assert direct == rebuilt


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    count = 0
    for m in [7,128,256,4729]:
        for t in [F(1,10**6), F(1,4), F(9,10), F(1)]:
            for delta in [t, F(57,10)]:
                for i in [1,m//2,m-1]:
                    check(m,t,delta,F(12,13),F(5,13),F(4,5),F(3,5),i)
                    count += 2
    print(count, 'mixed-term comparisons passed')
