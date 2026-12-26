"""Independent bounds for the sharpened even localization. Python 3.8+."""
from fractions import Fraction as F
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")


def up(x):
    """Round the positive square root upwards to a multiple of 2^-36."""
    grid = 1 << 36
    return F(1 + isqrt(int(x * grid**2)), grid)


def tau(s):
    if s < 1:
        return F(5, 2)
    return up(1 + F(2)/(2*s-1))


def exp_lower(y):
    return sum(y**k/factorial(k) for k in range(33))


def atan_partial(n, k):
    return sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(k+1))


# Machin's identity and alternating series.
PI = F("3.141593")
pi_lo = F("3.141592")
assert 16*atan_partial(5, 5) - 4*atan_partial(239, 2) > pi_lo
assert 16*atan_partial(5, 6) - 4*atan_partial(239, 1) < PI
log2 = F(".693148")
assert exp_lower(log2) > 2
for k, cap in [(1, ".694"), (8,"5.546"), (12,"8.318"), (9,"6.24"), (13,"9.02")]:
    assert k*log2 < F(cap)


def mixed(r, low, high, ray=False):
    """Majorize (7) and (9), expanding the common factors.

    With ray=True, low=high=a*r. Keep only terms decreasing after
    normalization when r grows along S=a*r.
    """
    rad = up(r)
    log_r = (r.bit_length()-1)*log2
    assert 2**(r.bit_length()-1) == r
    m = 2*rad + PI
    z = 3 if low < 8 else F(5, 2)
    y = z if low < 1 else min(z, F("1.002")*tau(low) + F("2.84")/low)
    if low:
        eta = min(F("1.03"), F(".824")*tau(low)*up(1/low))
        b = min(4, up(1+4/low**2))
    else:
        eta, b = F("1.03"), 4
    d = min(z*m, y*m + 4*z)
    h = 3*y*rad
    err = F("1.51")*m
    if not ray:
        d = min(d, high*(F(".585")*log_r**2+F("1.84")+2*(log_r+2)/r))
        h = min(h, high*(F("2.34")*log_r+F("1.17")+F(4,r)))
        err = min(err, up(high)*(log_r+F("3.04"))*F("1.83"))
    u = (F(9,8)*(d+z*PI) + F("5.51")*up(F("2.17")*z*high) +
         F("1.26")*h + PI*high + err)
    first = u*eta*F(101,100*r)
    second = b*F(26,25*r)*(F("6.5")+F(".91")*PI*tau(low)*high*up(F(1,r)))
    return first+second, first, second


def row(r, lo, upper, target, ray=True):
    # A relative mesh with ratio at most 385/384 after S=1.
    lo, hi = F(lo), F(upper)
    if ray:
        hi *= r
    top = [F(0)]*3
    while lo < hi:
        step = F(max(1 << 20, int(lo*(1 << 20))), 384 << 20)
        nxt = min(hi, lo+step)
        top = list(map(max, top, mixed(r, lo, nxt)))
        lo = nxt
    if ray:
        top = list(map(max, top, mixed(r, hi, hi, True)))
    # Decimal reporting rounds up, independent of the exact assertions.
    print(r, upper, "upper bounds in millionths", *(1+int(x*10**6) for x in top))
    assert top[0] < F(target)
    if target == ".065":
        assert top[1] < F(".032") and top[2] < F(".034")


def mixed_constants():
    assert F(10,3) < F("1.83")**2
    assert (2/pi_lo)*(1+1/(2*F("1.35")**2)) < F(".91")**2
    assert F("1.35")**3/3 < F(".91")**2
    assert F("1.026")**2 + F(20,513)**2 < F("1.03")**2
    assert F("1.501")*F(3,2)*(1+F(6,1025)) < F("2.27")
    assert F(513,256) < F("2.004")
    assert up(F(513,512)) < F("1.002")
    assert F("2.004")*up(2) < F("2.84")
    for s, cut, max_ratio, bound in [(2, F(".6"), 1, 3), (8, F(".5"), F(2,3), F("2.5"))]:
        assert F("2.17")*cut*F("2.004") < bound
        assert F("1.002")*tau(s) + max_ratio/cut < bound
    assert F("1.002")*tau(8) + F("2.84")/8 < F("2.5")
    assert 1 + F(1,513) + F(12,513**2) < F("1.003")
    assert F("1.001") * tau(512) * up(F(513,512)) < F("1.005")
    assert F("1.005")*F("1.003") < F("1.01")
    assert (1+F(1,4*255))*up(F(256,255)) < F("1.01")
    assert 1/(1-F(513,512**2)) < F("1.002")
    assert F(5,4)*F("1.002")**2 < F("1.26")
    assert sum(up(F(1,j**3)) for j in range(1,17))+F(1,2) < F("2.625")
    assert (F("2.625")+PI/16)**2 < 8
    assert F(".585")*PI < F("1.84")
    assert (10*log2+2)/256 < F(".04")
    assert F(3,4)*F(513,256) < F("1.51")
    assert F("1.026")*F("1.003") < F("1.04")
    assert F(".91")*up(2) < F("1.29")
    assert F("3.75")**3*3*F("1.29")**2 < F("6.5")**3


def scalar_and_heads():
    for m,k,bound in [(256,8,".339"), (4096,12,".3565")]:
        log_m = {8: F("5.546"), 12: F("8.318")}[k]
        lb = F(2,3)-F(4,9)*F(".694")-(F(3,4)+F(1,4*m))*(1+log_m)/m
        assert lb > F(bound)
    assert F("5.62")*F(".3565") > 2
    n = 513  # N, the least odd terminal degree under consideration.
    a = F(2,n*n)
    ell = 1+a
    bend = F("1.501")
    assert F(3,2)*ell**2/(1-6*a) < bend
    assert bend*n/(4*(2*n-1)) < F(".189")
    assert (2+F(1,n-2))*(1+F(1,n-1)) < F("2.01")
    dev = bend*F("2.01")*F(3,8)
    assert 1+dev < F("2.14") and F(".189")*F(5,2)+dev < 2
    assert 1+F("2.14")*6/n < F("1.026")
    assert 1 + F(3,2)*bend < F("3.26")
    assert ell*up(3) < F("1.8")
    assert up(PI/2) < F("1.254") and 6*up(PI/2)/pi_lo + a*up(n) < F("2.5")
    assert (1+a)*(F(5,2)/(1-6*a)-1) < bend
    assert (1+a)*F(3,8) < F(".376")
    assert 1 + F(7,8)*bend < F("2.32")
    assert 1 - F(".189")*6*F(5,2)/n - bend > -1
    for s, ir, bet, jbound in [(512,2,"1.61","1.84"), (256,2,"1.62","1.84"),
                                (16,2*up(F(1,3)),".97","1.85")]:
        ratio = up(1+F(4,s*s))
        assert ell*F(".8")*tau(s)*ratio*ir < F(bet)
        assert F("1.83")*ratio < F(jbound)
    assert F("1.026")*ell*n/(2*n-1)*up(1+F(4,16**2)) < F(".53")
    assert F("1.026")*ell*n/(2*n-1)*4 < F("2.1")
    start = F(".339") - F(3,n)
    assert ell*F("1.61")*F("2.5") < F("4.04")
    assert F(n,2*n-1) < F(".51")
    assert F(".8")*bend*F(3,2)*F("1.84") < F("3.33")
    assert start - F("7.88")/512 > F(".317")
    for s, bet, coeff, mf, j, result in [(256,"1.62","1.39","2.32","1.84",".309"),
                                        (16,".97","1","1","1.85",".302")]:
        loss = ((F(bet)*2*F("1.254")+F(".53"))/512 +
                F(".8")*(F(bet)*F(coeff)+F(mf)*F(j))*up(F(1,512*s)))
        assert start-loss > F(result)
    v = F(1,32)
    assert 16/(1-v*v) < F("4.01")**2 and F("4.01")*ell < F("4.02")
    assert 1+2*ell+F(".189")*6*F(5,2)/n+bend*F(11,6) < 6
    assert F("4.01")*(v+F("1.254")*132/n**2) < F(".13")
    small = (F("4.02")*2*v**2*F("1.254")*up(F(1,n)) +
             F(".8")*up(F(1,512))*(F("4.01")*(6*v**2+F(6,n*n))+F(".13"))+F("2.1")/n)
    assert small < F(".011") and start-small > F(".30")


def horizontal():
    r = 8192
    dev = F("5.62")
    assert (1+F(2,r*r))*dev < F("5.63")
    assert tau(r) < F("1.0001") and 1-2*dev/r > F(".998")
    assert 2*F(".8")*tau(r)*up(F(4,3))**2 < 3
    assert F("1.501")*F(3,2)*F(".8")*F("1.84")/2 < F("1.66")
    assert F("2.17")*dev/r+3*up(F(1,r**3)) < F(".002")
    assert F(".998") - F("5.63")*400*tau(r)/r > F(".72") > F(".073")*dev
    assert F("1.0001")**4 < F("1.001")**4 * F(".9999")**3
    assert F(".998") - F("1.001")*up(F(1,2)) > F(".041")*dev
    assert F(".998") - F("1.001")*F(".563") > F(".065")*dev
    assert F(".073")*dev < F(".411") and F(".065")*dev < F(".366")
    assert F(".041")*dev < F(".231")
    assert 4 < 3*F("1.16")**2
    assert 1 < F(".9999")*F("1.001")**2
    y = F("2.31")
    w = y/r
    v = F(".99999")
    assert F(".41")*F("5.63") < y and 1-w*w > v*v and 1-F(20,r*r) > v
    assert 1/v**2 < F("1.001")
    assert F(".91")/F(".8") < F("1.14")
    # Bound F-lambda*c_0*f_0 using u>=1/2, |P_n|<=1 and e*zeta<=1.501*delta/4.
    wave = F(".91")*up(8*F(r+1,r**2))
    assert (F(".51")*dev*(wave+dev/r) +
            3*F("1.501")*dev*F(".8")*up(F(2,r-3))/4 < 2)
    phase_sum = (F("1.003")*dev*F(".91")*F(".8")*up(2)*F("1.001")*
                 (PI+F("2.28")*F("1.25")*(F("2.625")/64+PI/4096)))
    assert phase_sum < 19 and 2*r/PI > 72**2
    assert r*w**3+w/(2*v) < F(".0002")
    assert 1/(1-w*w)-1 < F("1e-6")
    assert 1/(1-3*w/(4*v*r))-1 < F("1e-6")
    assert F(21,72)+F(".012") < F(".31") < 2*v/PI
    cos_lo = sum((-1)**k*y**(2*k)/factorial(2*k) for k in range(6))
    sin_lo = sum((-1)**k*y**(2*k+1)/factorial(2*k+1) for k in range(6))
    assert 2*cos_lo + sin_lo/F(".41") > F(".45")
    assert F(".032")*dev/v < F(".181")
    assert F("1.001")**2 < F("1.003") and 2*F(".181")**2 < F(".066")
    assert F(".998")-up(F("1.003")/4) > F(".49")
    c = F(".409")**2
    assert F(".41")*v > F(".409") and 3*c < F(".51")
    assert (1+c)**3 * F(".79")**2 < 1
    assert F(".998")*(1+c/(1+c))-up((F("1.003")+F(".066")*c)/(1+c)) > F(".208")
    assert F(".034")*dev < F(".192")
    assert 9460**2*3 > 4*8192**2


if __name__ == "__main__":
    mixed_constants()
    scalar_and_heads()
    horizontal()
    row(512, 0, 16, ".273", False)
    row(512, 16, 128, ".170", False)
    row(512, 128, 1, ".300")
    row(8192, 0, ".501", ".041")
    row(8192, 0, "1.001", ".065")
    row(8192, 0, "1.16", ".073")
    print("PASS")
