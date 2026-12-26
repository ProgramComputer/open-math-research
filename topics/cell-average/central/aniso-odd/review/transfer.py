"""Symbolic checks for weighted divided differences and scalar reductions."""
from sympy import QQ, cancel, legendre, symbols, integrate, simplify, log
from sympy.polys.rings import ring

def finite(n):
    # h is the endpoint weight, c the free coefficient of the second solution.
    R, x, h, c = ring('x,h,c', QQ)
    u = 1-x*x
    M = [-u*c-x*h]
    for j in range(4*n):
        moment = (QQ(1,j+1)-h) if j%2 == 0 else 0
        M.append(x*M[-1]+u*moment)
    def evaluate(p):
        return sum(b*M[i]*h**j for (i,j,k), b in p.items())
    P = [R.from_expr(legendre(i,symbols('x'))) for i in range(2*n+2)]
    Z = [c, x*c-1]
    for j in range(1,2*n):
        Z.append(((2*j+1)*x*Z[-1]-j*Z[-2])/(j+1))
    for j in range(n):
        assert evaluate(P[2*j]) == -u*Z[2*j]-x*h
    for k in range(1,n+1):
        p = P[2*k]
        d = p.diff(x)
        T = 2*k*(x*Z[2*k]-Z[2*k-1])
        C = k*(2*k+1)
        assert evaluate(d) == T+1-h*C
        assert p*T+u*d*Z[2*k] == -1
        F = p*(1-h*(k+1)*(2*k+1)) + h*P[2*k+1].diff(x)
        assert F == p*(1-h*C)+h*x*d
        H = -u*(1-h*C)*Z[2*k]+h*x*T
        for j in range(n):
            e = P[2*j]
            D = (T*e+1 if j <= k else -u*d*Z[2*j])-h*C
            assert evaluate(d*e) == D
            assert evaluate(x*d*e) == x*D
            if j < k:
                assert evaluate(F*e) == H*e
        # Sum of all ordinary even entries gives the exceptional element.
        ex = sum((4*j+1)*P[2*j] for j in range(k))
        N = k*(2*k-1)
        assert ex == P[2*k-1].diff(x)
        assert evaluate(ex) == (2*k-1)*(x*Z[2*k-1]-Z[2*k-2])+x*(1-h*N)
    print('PASS symbolic finite identities through m =', n)

def scalars():
    z, s, w, B, V, W = symbols('z s w B V W')
    # W is the full weighted sum, V its last value with coefficient w.
    diff = W/(z-s*B) - (W-w*V)/(z-s*(B-w))
    assert cancel(diff - w*(V+s*W/(z-s*B))/(z-s*(B-w))) == 0
    x, u, v, t, q = symbols('x u v t q')
    assert simplify(integrate(2/((1+x)**2*(2-x)),(x,0,1))
                    - (3+4*log(2))/9) == 0
    L = lambda y: 1-y*q
    def defect(g):
        return ((v-t)*g(u)+(t-u)*g(v))/(v-u)-g(t)
    phi = (t-u)*(v-t)/(L(t)*L(u)*L(v))
    assert cancel(defect(lambda y:y/L(y))-q*phi) == 0
    assert cancel(defect(lambda y:y*y/L(y))-phi) == 0
    print('PASS row increment, endpoint integral and chord identities')

if __name__ == '__main__':
    assert __debug__
    finite(12)
    scalars()
