"""Independent rational check of the tight endpoint n = 256.

The full range is checked by ../checks.cpp. This file does not read that code
or its output. Every square root is enclosed on a binary mesh.
"""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

B = 1 << 42


def down(x):
    return Q(isqrt(x*B*B // 1), B)


def up(x):
    return down(x) + Q(1, B)


D = Q("5.74")
m, N = 128, 257
v = Q(".866")
M = N * (N+1) // 2


def C(i):
    return (i+1)*(2*i+1)


def T(i):
    return M-C(i)


def A(i):
    j = m-i
    return D*(M+D)*(4*j+1)/(T(i)*T(j-1))


def coeff(i):
    return A(i)*2*C(i)/(4*i+3)


def cost(j):
    return Q(1, 2*j) + Q(1, 2*j-1)


def lam(i):
    return Q(4*i+3, 2)


def check(name, value, limit):
    assert value < Q(limit), (name, value)
    print(f"{name:<17} < {(value*10**9 // 1 + 1) / 10**9:.9f}")


def mixed():
    secular = 0
    derivative = [0, 0]
    joint = [0, 0]
    tangent = [[0, 0], [0, 0]]
    small = geom = geomd = 0
    for j in range(1, m):
        i = m-j
        k = 2*i+1
        secular += Q(M*C(i)*(4*j+1), T(j)*T(j-1)*T(i))
        for index, multiplier in enumerate((1/down(2*j*N), Q(1,T(j)))):
            derivative[index] += (multiplier*A(i)*Q(".8")*
                up((k+Q(".6"))*(1+2/((2*k+1)*v)**2)))
            joint[index] += multiplier*A(i)*Q(".84")*up(k+2/v)

        # Sum the column recurrence afresh from the endpoint each time.
        L = Q("1.14")/N + sum(cost(l) for l in range(j+1, m+1))
        Z = Q("1.3")*up(Q(N, 2*j))
        cross = (Z+up(Z*Z+4*L*N*N/T(j)))/(2*L)
        row = coeff(i)/down((k+1)*N) * (1 if j==1 else Q(m,i*j))
        if i == 1:
            row += coeff(1)/down(2*N)
        row *= Q(".84")*Q("1.003")
        small += row*L*up(max(2, cross))
        geom += row/down(2*j)
        geomd += row*up(N)/T(j)
        if j == 1:
            continue
        common = Q(".84")*Q("1.003")*coeff(i+1)*cost(j)/down((k+1)*N)
        for line, x in zip(tangent, [Q(".1"), Q(".8")]):
            y = (2*j-1)*x+Q("3.35")
            line[0] += common*(y+Q("3.35"))/(2*down(y))
            line[1] += common*(2*j-1)/(2*down(y))

    check("secular", secular, ".6515")
    check("S2 value", derivative[0], ".765")
    check("S2 derivative", derivative[1], ".026")
    check("joint value", joint[0], ".820")
    check("joint derivative", joint[1], ".030")
    check("small S", small, ".690")
    check("geom value", geom, ".076")
    check("geom derivative", geomd, ".012")
    for line, limits in zip(tangent, [(".233", ".978"), (".405", ".410")]):
        check("intercept", line[0], limits[0])
        check("slope", line[1], limits[1])


def waves():
    # Enclose the unrounded W by rounding the square root of W^2.
    # Each original rounded coefficient differs by at most 2 / 10^9.
    err = Q(2, 10**9)
    f = [0]*(m+1)
    mass = phase = inv = inv2 = damp = 0
    for diagonal in [m, m-1]:
        for j in range(m):
            i = diagonal-j
            if i == m:
                continue
            square = ((D*(M+D)/(T(i)*T(j)))**2 *
                      (lam(i)+Q(".1"))*(lam(j)+Q(".1"))*2 /
                      (Q("3.1415")*lam(m)))
            w = up(square)
            mass += w+err
            phase += (w+err)*abs(lam(i)-2*(m-j))
            inv += (w+err)/lam(i)
            inv2 += (w+err)/lam(i)**2
            damp += (w+err)/T(i)
            if i:
                f[m-j] += int(w*B)
    check("mass", mass, ".790")
    check("phase", phase, ".810")
    check("moment 1", inv, ".032")
    check("moment 2", inv2, ".009")
    check("damping", damp, ".00015")

    rounding = (2*m-2)*err
    change = sum(abs(y-x) for x, y in zip(f, f[1:]+[0]))
    check("variation", m*(Q(change,B)+2*rounding), "11.4")

    # Keep cosine of the grid angle exact. Truncate only the next
    # Chebyshev iterate. |U_j(cos theta)| <= j+1 bounds propagation
    # of a local error by j+1 after j further steps.
    P = 10
    h = P*m
    worst = 0
    for q in range(80*P+1):
        num, den = h*h-q*q, h*h+q*q
        previous, current = B, num*B//den
        value = 0
        for a in f[1:]:
            value += current*a
            previous, current = current, (2*num*current)//den - previous
        worst = min(worst, value)
    interpolation = Q(sum(p*p*a for p,a in enumerate(f)), 2*h*h*B)
    grid_error = mass*Q(m*(m+1), 2*B)
    check("cosine loss", Q(-worst,B*B)+interpolation+grid_error+rounding, ".100")


if __name__ == "__main__":
    mixed()
    waves()
