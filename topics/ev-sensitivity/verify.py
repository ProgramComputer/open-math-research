"""Exact samples of the supporting-price certificate, supplementary to Lean."""
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def profile(f, s):
    v0, v1, v2, u, v = 18, 14, 10, 9 + 4*s, 9 - 4*s
    a = F(6, 5)*4*f*(1-s*s)
    b = F(6, 5)*(4+f)/5*(1-s*s)
    c, d = (F(6, 5)*(1-r)*(1+f*r) for r in (s, -s))
    loads = [F(9, 2)+8*s*s, F(20), u*(v2-u), v*(v2-v)]
    n = loads[:2] + [loads[2]*c*c, loads[3]*d*d]
    assert all(0 < p <= z < 100 for p, z in zip(loads, n))
    assert 8 <= u <= v0 and 8 <= v <= v0
    leaves = ((v2-u)**2 + (v2-v)**2)/2
    assert v2*(v1-v2) == sum(loads[1:]) + 2*leaves
    assert v1*(v0-v1) == sum(loads) + F(3, 2)*(8+leaves)
    assert 0 < a < 1 and 0 < b < 1
    for h, voltage in ((c, u), (d, v)):
        assert 1 < h < 2 and h + b - a/2 == voltage*(h-a/4)/5
    assert 5*b < 13*a
    g = F(14, 20)*(b+a/2) + (u*u*(c-a/4) + v*v*(d-a/4))/100 - 3*(b-a/4)
    assert g == F(6, 500)*(-22+232*f+(72-282*f)*s*s) < 0
    return n, loads


def distance(x, y):
    return sum(abs(a-b) for a, b in zip(x, y))


def main():
    for j in (2, 3, 6, 12, 24):
        t = F(1, 10**j)
        y, x = profile(F(9, 100), t)
        z, q = profile(F(17, 200), F(4838, 4847)*t)
        dz, dx = distance(y, z), distance(x, q)
        assert 0 < dz <= 2010*t*t and dx > t/10
        print(f"t=10^-{j}, gain exceeds {dx // dz}")
    print("PASS. Five rational pairs.")


if __name__ == "__main__":
    main()
