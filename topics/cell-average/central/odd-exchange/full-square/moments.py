"""Check the two running sums in (1) against direct polynomial moments."""

from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from exact import C, B, Transfer, add, scale, product, at


def verify(m, t, h, x, y):
    z = C(m)+t*h
    a, b, g = 1/z, t/z, h*(z-t)
    X = Transfer(m, x, a, False)
    Y = Transfer(m, y, b, False)
    A = [F(0)]*(m+1)
    V = [F(0)]*(m+1)
    A[m] = F(1)
    for i in range(1, m):
        j = m-i
        A[i] = g*t*(4*j+1)/((z-C(i))*(z-t*B(j)))
        V[j] = g*t*(4*i+1)/((z-t*C(j))*(z-B(i)))
    gap = 1-t*C(m)/((z-t*C(m))*(z-1))-sum(
        V[j]*C(j)/(1-a*B(m-j-1)) for j in range(1, m))/g
    V[m] = g*(t*gap+t*z/((z-t*C(m))*(z-1)))/z
    ell = g*(z-t*C(m))*gap/z
    left = [scale(A[i], X.C[i]) for i in range(m+1)]
    right = [scale(V[j], Y.C[j]) for j in range(m+1)]
    right[m] = add(right[m], scale(ell, Y.P[m]))
    direct = F(0)
    for i in range(1, m+1):
        j = m-i
        for r in range(1, m+1):
            l = m-r
            bracket = X.apply(left[i])*X.w[l]-at(left[i], X.V)*X.apply(X.W[l])
            direct += bracket*Y.apply(product(Y.W[j], right[r]))
    P = sum(at(left[i], X.V)*Y.w[m-i] for i in range(1, m+1))
    G1 = sum(at(right[r], 1)*X.w[m-r] for r in range(1, m+1))
    G = sum(at(right[r], Y.V)*X.w[m-r] for r in range(1, m+1))
    # Undo the endpoint terms without assuming that h is the spectral root.
    endpoint = sum((at(left[i], 1)-at(left[i], X.V))*at(Y.W[m-i], 1)
                   for i in range(1, m+1))-g+G1
    full = X.D[0]*P+(direct-a*b*g*X.f*Y.f*endpoint)/V[m]
    L = [A[i]*(X.theta[i]-(1-a*C(i))*X.f) for i in range(m+1)]
    u = v = p = q = corr = calc = F(0)
    for i in range(1, m+1):
        j = m-i
        calc += Y.w[j]*(L[i]*(1+u)-A[i]*X.c[i]*v)
        if j:
            u += X.w[i]*V[j]*Y.theta[j]/V[m]
            v += X.D[i]*V[j]*Y.theta[j]/V[m]
            corr += 2*j*V[j]*(at(X.W[i], 1)-X.w[i])*at(Y.W[j], 1)/V[m]
    for i in range(m-1, 0, -1):
        j = m-i
        p += X.w[i]*V[j]*Y.c[j]/V[m]
        q += X.D[i]*V[j]*Y.c[j]/V[m]
        calc += Y.D[j]*(L[i]*p-A[i]*X.c[i]*q)
    assert G == at(right[m], Y.V)+V[m]*p
    assert full == calc+g*a*b*X.f*Y.f*corr


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    count = 0
    for m in range(2, 11):
        for t, x, y in [(F(1, 5), F(0), F(1)), (F(3, 8), F(1), F(0)),
                        (F(3, 4), F(0), F(0)), (F(9, 10), F(2, 3), F(4, 5)),
                        (F(1), F(3, 5), F(2, 7))]:
            verify(m, t, 1+2*t, x, y)
            count += 1
    print(f"PASS {count} rational moment tests")
