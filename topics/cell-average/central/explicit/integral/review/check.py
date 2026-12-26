"""Independent rational checks for the radial certificate. Python 3.10+.

Supply an optional complete log from certify.py or plain.py as an argument.
This checks a log for consistency. It does not generate the samples.
"""
from fractions import Fraction as Q
from math import comb, factorial, prod
from pathlib import Path
import sys


def cardinal():
    # First expand each cardinal polynomial in powers of the argument, then
    # replace x^m with Bernstein coefficients binom(k,m) / binom(31,m).
    nodes = range(-15, 17)
    def column(i):
        coef = [Q(1)]
        for j in nodes:
            if j != i:
                coef = [(a-j*b)/(i-j) for a,b in zip([0]+coef,coef+[0])]
        return [sum(coef[m]*comb(k,m)/comb(31,m) for m in range(k+1))
                for k in range(32)]
    rows = list(zip(*map(column, nodes)))
    norm = max(sum(map(abs, row)) for row in rows)
    def correction(i):
        data = [max(0, j-i) for j in nodes]
        return max(abs(sum(v*d for v,d in zip(row,data))
                       - ((31-k)*data[15]+k*data[16])/Q(31))
                   for k,row in enumerate(rows))
    loss = sum(map(correction, nodes[1:-1]))
    assert norm < Q("1.979") and loss < Q(".347")
    print("Cardinal norm and second-difference bound", float(norm), float(loss))


def bounds():
    # Bound e by its series and a geometric tail. Use pi > 3.14.
    e = sum(Q(1, factorial(k)) for k in range(12))
    E = e + Q(13, 12*factorial(12))
    eta = 1/e**24
    left = eta*(6264+3*522*eta*(1+2*eta*522)+6)
    right = eta*(3132*25/(1-eta)+3*522*(1+522*25)+6)
    assert left+right < Q(".000775")
    assert 2*(left+right) + 4*10**8/(e**30-2) < Q(".004")
    assert 10**8/e**27 < Q(".001")
    assert 10**8*E**16*factorial(16)**2/32**32 < Q("1e-6")
    ratio_sq = prod(Q(2*j+1,2)**4 for j in range(16))/min(
        Q(33,2)**64, prod(121+Q(j*j,4) for j in range(32)))
    assert ratio_sq < Q("4e-12")**2
    assert Q("4e-12")*10**8*172/(22*Q("3.14")) < Q(".001")
    assert 6*10**8 * E**29/(e**69-1) < Q("1e-8")
    assert 3150/e**15 + 29*10**6/e**26 < Q(".001112")
    # Upper bound 11 for the Cauchy exponent at radius 8.
    assert 8*(Q("1.32")+Q(11,912)) < 11
    remainder = Q("1.43")*E**11/8**32/7
    assert remainder < Q("2e-25")
    err = [Q(0), Q(0)]
    for i in range(1, 33):
        err.append((Q(".011")+Q("1.32")/i)*err[-1]+Q(".015")/i*err[-2]+4+Q(14,i))
    assert sum(err) < Q("235.13")
    assert 5401*Q("1.415")*(Q(236, 2**60) + remainder)+Q("1e-17") < Q("1.6e-12")
    # exp(-.01) < 1/1.01005.
    assert Q(".04")*E**15*(1+1/Q(".01005")) < 13_200_000
    g, gd = 83, 13_200_000
    assert Q("4e-11")*(g+Q("1.31")*gd)+Q("1.6e-11")*(522*g+gd) < Q(".000904")
    assert Q(9000, 2**53-9000) < Q("1e-12")
    assert Q("1e-12")*(8*(g+Q("1.31")*gd)+4*(522*g+gd)) < Q(".000192")
    assert sum(map(Q, [".15",".032",".0001",".0041",".004"])) < Q(".20")
    L = 20*Q(".694")
    assert sum((L/20)**i/factorial(i) for i in range(8)) > 2
    assert (340*L**2+10000*L+75000)/2**20 < Q(".267")
    assert Q(2,3)-Q(4,9)*L/20 > Q(".358")
    assert 1-Q(".267")-Q(".20")/Q(".358") > 0
    print("Numerical majorants passed")


def check_log(path):
    lines = iter(Path(path).read_text().splitlines())
    assert next(lines).startswith("grid (1468,) (2399,) setup ")
    coeffs = list(map(Q, ["1", ".35", ".35", ".1225", "1.4"]))
    def loss(v):
        return sum(x*y for x,y in zip(v, coeffs, strict=True))
    for mode in range(2):
        worst = [Q(0)]*5
        for k in range(-447,232):
            i, j, *data, printed = next(lines).split()
            assert (int(i),int(j)) == (mode,k)
            assert len(data) == 5 and min(map(Q, data)) >= 0
            worst = list(map(max, worst, map(Q, data)))
            assert abs(loss(worst)-Q(printed)) < Q("1e-6")
        label, i, *values, total = next(lines).split()
        assert label == "Worst" and int(i) == mode
        exact_print = list(map(Q, values))
        assert max(abs(x-y) for x,y in zip(exact_print, worst, strict=True)) < Q("1e-7")
        assert abs(loss(exact_print)-Q(total)) < Q("1e-14")
        assert loss(exact_print) < Q(".15")
        print("Order",mode+1,"679 slices, loss", total)
    assert next(lines, None) is None


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cardinal()
    bounds()
    for arg in sys.argv[1:]:
        check_log(arg)
