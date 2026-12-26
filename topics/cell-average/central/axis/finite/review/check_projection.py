"""Outward rational bounds for projection.md and sampling.md."""
from fractions import Fraction as Q
from math import factorial, isqrt


def lo(t):
    t = Q(t)
    return Q(isqrt(t.numerator*10**32 // t.denominator), 10**16)


def hi(t):
    return lo(t)+Q(1, 10**16)


def test(name, value, bound):
    assert isinstance(value, Q) and value < Q(bound), (name, value, bound)
    print("PASS", name, format(float(value), ".11g"), "<", bound)


atan = lambda d, n: sum(Q((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(n))
pi = 16*atan(5, 14)-4*atan(239, 15)
Pi = 16*atan(5, 15)-4*atan(239, 14)
assert Q("3.141592653589793") < pi < Pi < Q("3.141592653589794")
center = Q.from_float(3.141592653589793)
padding = Q.from_float(1e-15)
assert center-padding < pi < Pi < center+padding
assert Pi/2 < Q("1.571")
test("binary64 Taylor", Q("1.571")**32/factorial(32), Q.from_float(1e-26))
test("integer Taylor", Q("1.571")**22/factorial(22), Q(1, 2**48))
log2 = sum(Q(2,(2*k+1)*3**(2*k+1)) for k in range(15))+Q(9,4*3**31)

def radius():
    m = Q(4096)
    inv = 1/m
    log = 12*log2
    ratio = Q(1, 8)
    pb = lo(pi*m)
    test("x lower bound squared", Q(".992")**2, 1-ratio**2)
    test("centered sum", Q("3.01")*(Pi+(3*Q("1.251")-2)*hi(2/m)+Q("1.251")*2*Pi/m), "9.6")
    test("first R factor", 3*(2*m*m+m+2)/(2*m*m), "3.001")
    test("second R factor", (2*m+1)/(m-1), "2.002")
    test("g at j=1", Q(".15")+1/(2*(4*m-3)), ".151")
    test("R", Q("3.001")*Q("2.002")*max(5*Q(".151"),3*Q(".251")), "4.7")
    test("N", Q("1.05")/Q(".992"), "1.07")
    test("odd derivative squared", Q("4.5")*16/(15*pi), Q("1.4")**2)
    test("even difference", Q("1.4")*(2+Q(1, 15))/2, "2")
    test("reciprocal squares", sum(Q(1,k*k) for k in range(1,21))+Q(1,20), "1.65")
    test("S log", Q("4.7")*(2+Q("1.002")/m), "9.41")
    test("S inverse", Q("4.7")*Q(".51")*Q("1.65"), "4")
    S = Q("9.41")*(1+log)+4
    # These bound S*v/m and S/m. Terms with 1/v use u/v <= 1/8.
    test("S normalized", S/m, ".023")
    D = Q("1.07")*ratio/lo(m)*Q("4.7")*(3+Q(".51")*Q("1.7")+Q("1.001")*hi(2/m)*(1+log))+S/(2*m)
    test("D sum", D, ".053")
    test("D upper half", Q("1.07")*ratio*hi(2)+Q(".5"), ".7")
    test("Delta", Q(".053")*hi(2)/pb+Q("4.7")*Q("1.001")*3*Q(".7")/(m*lo(pi)), ".003")
    W = Q("4.7")*(1+log+Q(".85"))*hi(2)/pb+Q("4.7")*Q("1.001")*3/lo(pi)
    test("W_m(y) scaled", Q("1.01")/pb, ".009")
    test("W difference scaled", (2*W+300*Q("1.01")/pb)/(2*m-300), ".003")
    test("alpha sum", Q("4.7")*Q("2.01")*((1+log+Q(".85"))/m+Q("1.001")*Q("1.65")/2), "17")
    test("W sum", 2*Q(".023")+Q(".012")*17/m, ".047")
    test("K first inner", Q("15.2")*(5+Q("4.01")*Q("2.01")*Q(".012")/2), "78")
    test("K second inner", Q("15.2")*(Q("4.01")/2+Q("2.5")*Q("1.07")*hi(2)*ratio), "39")
    test("K", (Q(".053")*78+Q(".047")*39)/pb, ".053")
    test("main negative", -(2*m/(2*m+3)-Q(".003"))*(1-3/(2*m*m)), "-.995")
    test("second line", (Q("1.003")*Q(".003")+Q(".003")*Q(".009"))*101/lo(m), ".005")
    test("third line", 2*Q("1.07")*Q("1.01")*Q("13.10")*ratio/pb+100/(m*lo(pi)), ".046")
    test("constants", 6+3/(m*m), "6.01")
    var = 2*Q("3.01")*(Q("2.4")*(1+1/(4*(m-1)))+Q("1.25")*(1+1/(m-1))*(1+1/(4*m-3)))
    test("variation", var, "23")
    test("odd wave", hi(2*Pi), "2.51")
    test("odd wave shifted", hi(Pi)/2, ".887")
    test("long part", (Q("6.01")+(23*Q("2.51")+4*Q(".887")*Q("1.2")*Q("9.6"))*hi(ratio))/pb, ".363")
    test("D zero", 1/(2*m*m)+(ratio**2*4*log2+Q(".887")*hi(ratio**3/m))/Q(".992"), ".05")
    test("E", (18+3*Q(".05")*2)/pb, ".165")
    test("total cost", Q("1.003")*Q(".363")+Q(".005")+Q(".046")+Q(".053")+Q(".165"), ".995")


def sampling():
    m = Q(8)
    test("Laurent tail", 2*10**8*m**16/((m-1)**37*(1-1/(m-1))), "1e-6")
    test("analytic A_i factor", Q("1.25")*3*4/(3-1/m), "8")
    test("analytic gamma factor", Q("1.25")*(3+1/m**2)/4, "1")
    test("analytic G factor", (700*60000/m**2+400*(200/m**7+2800/m**4+270000))/2, "1e8")
    test("sampling threshold", Q("1.966001")/(1-Pi**2/200)**3+Q("1e-6"), "2.29")
    assert 226*136*181 == 5563216
    assert Q("2.29") < Q("2.3125")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    radius()
    sampling()
