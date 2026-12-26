"""Compare state.hpp with independent Legendre solutions and all switch positions.

Uses Python 3.10+, the standard library and Clang. Run with the directory
containing state.hpp as an optional argument. Temporary files are removed.
"""
from decimal import Decimal as D, getcontext
from math import factorial
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import sys

getcontext().prec = 48
if not __debug__:
    raise RuntimeError("Run without -O")
FOLDER = Path(__file__).resolve().parent
SOURCE = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else FOLDER.parent / "compact"
PROBE = r"""
#include "state.hpp"
int main(int argc, char **argv) {
    assert(argc == 5 && L == 2);
    int m = atoi(argv[1]);
    Engine engine(m);
    vector<Pair> x(m);
    vector<Rw> y(m);
    engine.column(atof(argv[2]), x.data());
    for (int i=0; i<2; ++i)
        engine.row(atof(argv[3+i]), y.data(), i);
    for (int j=1; j<m; ++j) {
        for (auto z : {x[j].zero, x[j].inf})
            printf("%.17g %.17g %.17g %.17g %.17g ", z.a,z.b,z.c,z.d,z.e);
        printf("%.17g %.17g %.17g %.17g\n", y[j].r[0],y[j].s[0],y[j].r[1],y[j].s[1]);
    }
    for (auto s : {scoreAngles<true>(.5,m,x.data(),y.data()),
                   scoreAngles<false,true>(.5,m,x.data(),y.data())})
        for (int i=0; i<2; ++i)
            printf("%.17g %.17g %.17g %.17g %.17g\n",
                   s.orig[i],s.orig0[i],s.rev[i],s.rev0[i],s.small[i]);
}
"""


def solutions(m, angle):
    """Use three-term recurrences and their derivatives.

    At the given x subtract atanh(x) times P from the second Legendre
    solution, with the factor held fixed when differentiating.
    """
    t = D(angle)/(2*m)
    x, u = (sum((-1)**k*t**(2*k+r)/factorial(2*k+r) for k in range(24))
            for r in range(2))
    a = D(1), D(0), D(0), 1/(u*u)
    rows = [None, (x, D(-1), D(1), x/(u*u))]
    for k in range(1, 2*m):
        b = rows[-1]
        rows.append(tuple(((2*k+1)*(x*b[i]+(b[i-2] if i>=2 else 0))-k*a[i])/(k+1)
                          for i in range(4)))
        a = b
    p, z, dp, dz = rows[-1]
    scale = u/(2*m)
    states = [None]
    for k in range(2, 2*m, 2):
        P, Z, dP, dZ = rows[k]
        det = P*dZ-Z*dP
        assert abs(det*u*u-1) < D('1e-33')
        # Invert the two-solution matrix at k and transfer forward to 2m.
        # Transpose the result and change off-diagonal signs to go backward.
        h1 = (p*dZ-z*dP)/det
        q1 = (p*Z-z*P)*k/(u*det)
        h2 = (dz*dP-dp*dZ)*scale/det
        q2 = (dz*P-dp*Z)*k/(2*m*det)
        states.append((h1, q1, h2, q2, x*dP/(2*m)**2))
    return x, u, p, scale*dp, states


def compare_entries(m, b, angles, numbers):
    n = 2*m
    M = n*(n+1)//2
    x, u, p, q, columns = solutions(m, b)
    rows = [solutions(m, angle)[4] for angle in angles]
    d = u/(n*x)
    channels = []
    for j in range(1, m):
        i = m-j
        G = M-i*(2*i-1)
        V = D(M*(4*i+1))/((M-(i+1)*(2*i+1))*(M-j*(2*j+1)))
        h, s, g, r, _ = columns[i]
        L, T = D(m)/i, D(n*n)/G
        eta = 1-D(2*i)/G
        sx, rx = s*L, r*L
        c = []
        for H, Q, R, S in [(h/(G*d)+eta*sx, g/(G*d)+eta*rx, eta*sx, g/(G*d)+eta*rx),
                           (sx, rx, sx, rx-h)]:
            c.extend(V*x*t for t in (p*S, q*R, -p*R-q*S, n*n*d*H, n*n*d*Q))
        for row in rows:
            c.extend((row[j][0], row[j][-1]))
        channels.append(c)
        delta = [abs(v-w) for v,w in zip(c, numbers[j-1], strict=True)]
        for k in (0, 5):
            assert max(delta[k:k+2])+delta[k+2]/2 < D("1e-10")*V*(10*L+6*T)
            assert delta[k+3]+delta[k+4]/2 < D("1e-10")*V*(1000*L+6*T)
        assert max(delta[10::2]) < D("1e-10") and max(delta[11::2]) < D("2e-10")
    return channels


def brute(channels, lane, poly):
    """Enumerate every prefix and every admissible pair of switch indices."""
    def minima(values):
        a,b,c,d,e = values
        A, C = a+d, min(D(0), c+e)
        hi, lo = sorted([abs(A-b), -C], reverse=True)
        root = hi+D(".414214")*lo if poly else (hi*hi+lo*lo).sqrt()
        return ((A+b-root)/2, min(0,d)+min(0,e)/D(2),
                A+(min(0,b-A)+2*C)/D(5) if not poly else D(0))

    y = 10+2*lane
    # Accumulate prefixes from left to right. Generate suffixes by subtraction.
    sums = [[D(0)]*10]
    for c in channels:
        sums.append([sums[-1][j]+c[j]*c[y+(j%5>=3)] for j in range(10)])
    orig = min(v[0]+v[3] for v in sums)
    orig0 = min(v[0] for v in sums)
    sx = [minima([sums[-1][i]-v[i] for i in range(5,10)]) for v in sums]
    sy = [minima([sums[-1][i]-v[i]-sums[-1][i+5]+v[i+5] for i in range(5)])
          for v in sums]
    return [orig, orig0] + [min(sx[i][k]+sy[j][k] for i in range(len(sums))
                                for j in range(i,len(sums))) for k in range(3)]


def test(exe):
    orders = [(129,1.25,3.25,4), (129,8,8,12), (167,4,4.5,5.5),
              (320,64,64,128), (512,128,150,173), (708,4,4,4.5),
              (4095,1.25,3,174)]
    checked = pairs = 0
    for m,b,*angles in orders:
        data = check_output([exe,*map(str,[m,b,*angles])],text=True)
        numbers = [list(map(D,row.split())) for row in data.splitlines()]
        assert len(numbers) == m+3
        channels = compare_entries(m,b,angles,numbers)
        checked += 14*(m-1)
        if m > 708:
            continue
        for poly in (False,True):
            for lane in (0,1):
                scores = brute(channels,lane,poly)
                obs = numbers[m-1+2*poly+lane]
                assert max(abs(a-b) for a,b in zip(scores,obs,strict=True)) < D('1e-9')
                pairs += m*(m+1)//2
    print(f"PASS {checked} scalar entries, {pairs} switch pairs counting lanes and score variants")


with TemporaryDirectory() as tmp:
    source = Path(tmp)/'probe.cpp'
    source.write_text(PROBE)
    exe = Path(tmp)/'probe'
    run(['clang++','-std=c++20','-O3','-ffp-contract=off','-I',SOURCE,source,'-o',exe],check=True)
    test(exe)
