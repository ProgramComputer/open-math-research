"""Independent rational enclosures for the scalar inequalities."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")


def root(x):
    # Lower and upper endpoints for nonnegative rational arguments.
    lo = isqrt((x.numerator << 80) // x.denominator)
    return F(lo, 1 << 40), F(lo+1, 1 << 40)


def intervals(points, count):
    for a,b in zip(points, points[1:]):
        for i in range(count):
            yield a+(b-a)*i/count, a+(b-a)*(i+1)/count


def mixed():
    v = F(".866")
    bounds = list(map(F, ["0", ".1", ".15", ".4", ".5", "1"]))
    for a,b in intervals(bounds, 512):
        left = F(".690")
        if a >= F(".1"):
            left = min(left, (F(".078")+F(".012")/a)/root(a)[0])
        right = min(F(".233")+F(".978")*b, F(".405")+F(".410")*b)
        s1 = left+right
        assert s1 < (F("1.030") if b<=F(".15") else
                     F(".790") if b<=F(".4") else F(".910"))
        if b <= F(".5"):
            s2 = F(".765")*(b+F(".006"))+F(".026")
            assert s1/v + s2/(v*root(v)[0]) < F("1.4")
        else:
            lead = F(".820")*F("1.006")+F(".030")/a
            x = b/(v*root(v)[0])+F(".040")/root(a)[0]
            assert lead**2*(x*x+F("1.001")**2/a) < F("1.41")**2
    print("PASS mixed estimates")


def check(region, r, rho0, rho1, h0, h1, target):
    # Binary partitions in the two coordinates. Test the squared loss
    # against the square of an explicitly positive remaining budget.
    r, rho0, rho1, h0, h1, target = map(F, [r, rho0, rho1, h0, h1, target])
    v = root(1-r*r)[0]
    v3 = v*root(v)[0]
    us = [(F(0), F(".15")), (F(".15"), F(".4"))]
    if region == 1:
        us = [(F(".4"), F(1))]
    elif region == 2:
        us = list(intervals(list(map(F, [".4", ".72", ".85", ".96", "1"])), 32))
        us[:32] = list(intervals([F(".4"), F(".72")], 64))
    hs = [(a,b,root(1-a*a)[1]) for a,b in intervals([h0,h1],512)]
    checked = 0
    for a,b in us:
        s = root(1-a*a)[1]
        u32 = b*root(b)[1]
        factor = F("1.003")/v3
        x = factor*u32
        y = F(".637")*factor*root(b)[1]
        e = F(".012") if a < F(".72") else 0
        y1 = F(".910")/v
        if region == 0:
            y1 = (F("1.030") if a==0 else F(".790"))/v
            y2 = F(".337")/v3
        elif region == 1:
            y2 = F(".796")/v3
        else:
            q = s**3/(3*a*a) + F("2.51")*r*r*s
            y = F(".637")*x*q
            y1 = min(y1, (F(".820")*F("1.006")+F(".030")/a)/root(a)[0])
            t = s/a
            wave = F(".024")*t/(1-t/16)**8+F(".0036")+(F(".1")+F(".26")*t)/257
            y2 = (F(".110")+F(".850")*r+F("1.054")*wave)/v3
        y1 += F(".080")*min(F(".5"),s*u32)
        for l,h,c in hs:
            top = rho1 if region!=2 or a<F(".85") else min(rho1, h/F(".36"))
            if top < rho0:
                continue
            for rho in (rho0,top):
                scale = (1+rho)/2
                budget = F(".999")-target+F(".987")*rho*l*l-scale*(e+y2)
                cost = (rho*c*x)**2 + (rho*c*y+scale*(h+F(".001"))*y1)**2
                assert budget > 0 and budget**2 > cost, (a,l,rho)
            checked += 1
    print("PASS", checked, "boxes, margin >", target)


if __name__ == "__main__":
    mixed()
    check(0, ".100", "0", "1", "0", "1", ".055")
    check(1, ".100", "0", ".2", "0", "1", ".086")
    check(2, ".100", ".2", "1", ".55", "1", ".103")
    check(2, ".045", ".2", ".8", "0", ".55", ".122")
    check(2, ".017", ".8", "1", "0", ".55", ".008")
