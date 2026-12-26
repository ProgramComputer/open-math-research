"""Independent checks for the odd angular bounds. Run with Python 3 and mpmath."""
from fractions import Fraction
from mpmath import iv

iv.dps = 80
m = 4096
t = Fraction(3, 4)
C = lambda i: i * (2 * i + 1)
B = lambda i: (i + 1) * (2 * i + 1)
M = C(m)
N = B(m - 1)


def bracket(h):
    # Increment in the first endpoint kernel. Round each exact summand down.
    z = M + t * h
    scale = 1 << 180
    lower = 0
    for i in range(1, m + 1):
        j = m - i
        term = t * (4 * i - 1) * z * B(j) / ((z - C(i)) * (z - C(i - 1)) * (z - t * B(j)))
        lower += (scale * term.numerator) // term.denominator
    if lower > scale:
        return 1
    if lower + m < scale:
        return -1
    raise ArithmeticError("Increase the kernel precision")


def near(n, d):
    # Enclose the exact integer ratio on a dyadic grid.
    q = (n << 220) // d
    return iv.mpf([q, q + 1]) / (1 << 220)


def geometry():
    # At degree k use (P_k, x P'_k) / x^(k mod 2).
    # Advance the column by one degree at a time and the two rows by
    # transposes in descending order. All transitions use exact integers.
    def step(k):
        n = k + 1
        return 8187 * n, -5, 8187 * n * n, 8187 * n, n * (8192 if k % 2 else 8187)

    p, S = [1], [0]
    a, c, d = 1, 0, 1
    for k in range(2 * m):
        A, B0, C0, D0, f = step(k)
        a, c, d = A * a + B0 * c, C0 * a + D0 * c, d * f
        if k % 2:
            p.append(near(a, d))
            S.append(near(c, d))

    def rows(tau):
        a, c, d = tau.denominator, -tau.numerator, tau.denominator
        result = [(near(a, d), near(c, d))]
        for k in reversed(range(2 * m)):
            A, B0, C0, D0, f = step(k)
            a, c, d = A * a + C0 * c, B0 * a + D0 * c, d * f
            if k % 2 == 0:
                result.append((near(a, d), near(c, d)))
        return result[::-1]
    tau = (Fraction(5, 8192) + Fraction(2, m)) / (4 * m)
    return p, S, rows(Fraction(0)), rows(tau), iv.mpf(tau.numerator) / tau.denominator


def obstruction():
    lo, hi = 1600767489421228, 1600767489421230
    assert bracket(Fraction(lo, 10**15)) == 1
    assert bracket(Fraction(hi, 10**15)) == -1
    h = iv.mpf([lo, hi]) / 10**15
    z = M + h * 3 / 4
    gamma = h * (z - iv.mpf(3) / 4)
    a, b = 1 / z, iv.mpf(3) / (4 * z)
    Gamma = gamma * a * b
    p, S, row_x, row_y, tau = geometry()

    def columns(weight, rows):
        W, D = [], []
        for i, (theta, deriv) in enumerate(rows):
            h = 1 / weight - C(i)
            g = h + 2 * i
            W.append((h * p[i] + S[i]) / g)
            D.append((theta - h * deriv) / g)
        return W, D

    W, D = columns(a, row_x)
    U, E = columns(b, row_y)
    A = [0] * (m + 1)
    V = [0] * (m + 1)
    A[m] = 1
    top = gamma
    for i in range(1, m):
        j = m - i
        A[i] = Gamma * (4 * j + 1) / ((1 - a * C(i)) * (1 - b * B(j)))
        V[j] = Gamma * (4 * i + 1) / ((1 - b * C(j)) * (1 - a * B(i)))
        top -= V[j] * C(j) / (1 - a * B(i - 1))
    # Use G(1,1) = gamma and the top coefficient identity.
    V[m] = Gamma / (1 - a) + b * top
    ell = top - M * V[m]
    G = ell * p[m] + sum(V[j] * S[j] * W[m - j] for j in range(1, m + 1))
    P = sum(A[i] * S[i] * U[m - i] for i in range(1, m + 1))
    T = P - G
    R = [2 * i * A[i] - 2 * (m - i) * V[m - i] for i in range(m + 1)]
    R[0] -= ell
    H = [V[j] * row_y[j][0] for j in range(m + 1)]
    H[m] += tau * ell
    # Exchange (8) via suffix sums, including both endpoint rows.
    M0 = d1 = w1 = d2 = w2 = 0
    for l in range(m, -1, -1):
        k = m - l
        M0 += H[k] * (W[l] * d1 - D[l] * w1) - R[l] * E[k] * (W[l] * d2 - D[l] * w2)
        d1 += D[l] * R[l] * U[k]
        w1 += W[l] * R[l] * U[k]
        d2 += D[l] * V[k] * S[k]
        w2 += W[l] * V[k] * S[k]
    assert 0 in (T - w1)
    AA = d1 - D[0] * R[0] * U[m]
    CC = sum(H[m - i] * (1 - a * N) / (1 - a * B(i - 1)) for i in range(1, m))
    QQ = sum(H[m - i] * D[i] for i in range(1, m))
    simple = M0 + D[0] * (T * H[m] - R[0] * G * E[m])
    F = simple - T * (AA * CC / R[m] - iv.mpf(8187) / 8192 * QQ)
    assert -87 < 1000 * F and 1000 * F < -86
    assert -393318 < T and T < -393317
    assert simple > 1
    print("F", F)
    print("P - G", T)
    print("F_*", simple)




def margins():
    # Additional bounds on coefficient transfer and the borrowed wave estimates.
    R, sqrt, pi = iv.mpf, iv.sqrt, iv.pi
    one = R(1)
    inv = lambda x: one / x
    m = 4096
    orig = 1 + R(3) / (2 * m)
    rev = R(".347") - inv(2 * m) / (1 - inv(C(m)))
    assert rev > R(".346")
    assert 3 * orig < R("3.002")
    assert R("1.001") * orig / R(".347") < R("3.01")
    assert R("1.001") / rev < R("3.01")
    assert R("1.001") * 3 * orig < R("3.01")
    assert R("3.002") * (1 + inv(2 * m)) < R("3.01")
    assert R("3.002") / (1 - inv(C(m))) < R("3.1")
    assert 3 * (2 + 3 * inv(m - 1)) < R("6.01")
    assert 5 * (2 + 3 * inv(2 * m - 3)) < R("10.01")
    assert R(".251") + inv(8 * (m - 1)) < R(".252")
    assert sqrt(R("3.25")) / (2 * sqrt(R(63)/64)) < R("1.25")
    assert R("3.1") * (inv(C(m)) + inv(sqrt(63))) < R(".4")
    assert 3 / sqrt(pi) < R("1.7")
    assert 8 * (1 + R(2)/m) < R("8.01")
    assert pi * sqrt(2) < R("4.45")
    assert R("4.45") * R("1.25") < R("5.57")
    assert R("3.01") * (1 + inv(m - 9)) * R("1.25") * m / (m - 9) < R("3.8")
    assert sqrt(R(m)/(m-8)) < R("1.002")
    assert inv(2) + R(8)/15 < R("1.034")

    m = 512
    assert 1 + inv(2*m) < R("1.001")
    assert R("1.001") * 3 < R("3.01")
    assert inv(R(".335") * (1 - inv(C(m)))) < 3
    assert 6 / R(".335") < 18
    assert R(3) / (C(m) * sqrt(pi * m)) < R(".001")
    assert 1 + inv(m) < R("1.002")
    assert R("4.01") * R(".62") < R("2.5")
    assert 1 + R("1.1") / sqrt(R(".62")) < R("2.5")
    assert 1 + R(".36") * sqrt(2) + inv(sqrt(pi)) < R("2.1")
    extra = 3 * sqrt(R(2)/m) + 2*pi/m
    wave = R("3.01") * (pi + R("1.251") * R("2.5") * extra
                         + 3 / sqrt(m-1) + R("1.1") * (3 + iv.log(m)) / sqrt(m))
    assert wave < R("13.10")
    M6 = lambda A, B: 4 * sqrt(R(A) * R(B) / m) + 2 * R(B) / m
    weight = R(2) / 3 * (R("1.001") * M6("4.01","2.5") + R(5) / (4*m) * extra)
    assert weight < R(".381")
    assert R("3.01") * R("1.002") * R(".381") < R("1.16")
    assert R("3.01") * R("2.5")**2 * M6("1.1",".51") < R("2.54")
    assert R("3.01") * R("1.001") * R("2.5") * pi**2 / 6 < 13
    top = (R("2.5") * 39 / (m*sqrt(pi*m))) * (1 + 2/pi * (2+pi/2))
    assert top < R(".02")
    assert 18/(pi*m) < R(".012")
    print("Additional transfer and wave constants pass.")



if __name__ == "__main__":
    margins()
    obstruction()
