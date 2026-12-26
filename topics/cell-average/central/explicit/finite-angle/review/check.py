"""Independent decimal checks of the two-projection test. Python 3.10+, Clang."""
from decimal import Decimal as D, getcontext
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import sys

getcontext().prec = 60
pi = D("3.14159265358979323846264338327950288419716939937510582097494459")
orders = (16, 37, 127)


def cospi(j, k):
    if j == 0:
        return D(1)
    if 2*j == k:
        return D(0)
    if 2*j > k:
        return -cospi(k-j, k)
    x = pi*j/k
    term = total = D(1)
    for i in range(1, 50):
        term *= -x*x/(2*i*(2*i-1))
        total += term
    return total


def read_samples(folder):
    """Use the production scalar path in a temporary reduced-grid probe."""
    src = check_output([sys.executable, "-B", "plain.py"], cwd=folder, text=True)
    start = src.index("        p=grid.size();")
    src = src[:start] + r"""
        int size = grid.size();
        vector<pair<int,int>> chosen;
        for(int i:{0,1,size/9,size/2,size-2,size-1}){
            auto [j,k]=grid[i];
            chosen.push_back(grid[i]);
            printf("axis %d %d %d\n",int(vertical),j,k);
        }
        grid=chosen;
""" + src[start:]
    start = src.index("            B c=k*2")
    src = src[:start] + """
            if(k!=0 && k!=nz/3 && k!=nz-1 && k!=nz)continue;
""" + src[start:]
    start = src.index("            s.err=max")
    src = src[:start] + r"""
            printf("level %d %d %d %d %d %.17g\n",int(small),q0,L,k,nz,l.err);
            for(double a:s.at(k))printf("%.17g\n",a);
        }
    }
}
""" + src[src.index("int main("):]
    with TemporaryDirectory() as tmp:
        p = Path(tmp)
        (p/"probe.cpp").write_text(src)
        run(["clang++", "-std=c++20", "-O2", "-ffp-contract=off", "probe.cpp",
             "-o", "probe"], cwd=p, check=True)
        for m in orders:
            rows = check_output(["./probe", str(m), str(m)], cwd=p, text=True)
            it = iter(rows.splitlines())
            axes = [[], []]
            for _ in range(12):
                _, vertical, j, k = next(it).split()
                axes[int(vertical)].append(cospi(int(j), int(k)))
            assert list(map(len, axes)) == [6, 6]
            for _ in range(8):
                tag, *pars, err = next(it).split()
                assert tag == 'level'
                yield m, axes, list(map(int, pars)), D(err), [D(next(it)) for _ in range(36)]
            assert next(it, None) is None


def C(i):
    return (2*i+1)*(i+1)


def spectral(m, pars):
    """Use all terms of the unseparated secular equation, bisect in z."""
    small, q0, L, k, g = pars
    M = D(C(m))
    c = cospi(k, g)
    if small:
        b = (1+c)/(24*M)
    else:
        q = (q0-1+((1-c)*L/2).exp())/10
        b = 1/(M+q)
    if not b:
        return M, D(0)

    def test(z):
        t = b*z
        return sum(t*z*(4*i+1)*C(m-i) /
                   ((z-C(i))*(z-C(i-1))*(z-t*C(m-i)))
                   for i in range(m+1))
    lo, hi = M, M+8
    assert test(hi) < 1
    for _ in range(165):
        z = (lo+hi)/2
        if test(z) > 1:
            lo = z
        else:
            hi = z
    assert abs(test(z)-1) < D('1e-37')
    return z, b*z


class Axis:
    """Usual Legendre polynomials and the second solution shifted at x."""
    def __init__(self, m, x, z, alpha, vertical):
        N = 2*m+1
        w2 = 1-x*x
        self.sq, self.x = w2, x
        P = [D(1), x]
        Z = [D(0), D(-1)]
        for l in range(1, N):
            for vec in (P, Z):
                vec.append(((2*l+1)*x*vec[-1]-l*vec[-2])/(l+1))

        def grad(V, i):
            j = 2*i+1
            return j*(V[j-1]-x*V[j])

        self.P = P
        self.der = [(grad(P, i)/w2 if w2 else D(C(i))) for i in range(m+1)]
        if vertical:
            d = z-alpha*C(m)
            self.L2 = (alpha*x)**2 + (d/N)**2*w2
            self.beta = (alpha*x*P[N]-d*grad(P, m)/(N*N))/self.L2
            gamma = (alpha*x*Z[N]-d*grad(Z, m)/(N*N))/self.L2
            p, h = x*self.beta, x*gamma
        else:
            p, h = P[N], Z[N]

        self.D = [p*grad(Z,i)-h*grad(P,i) for i in range(m+1)]
        self.W, self.W0 = {}, {}
        for i in range(1, m):
            c = alpha/(z-alpha*C(i))
            self.W[i] = w2*(p*Z[2*i]-h*P[2*i]) + c*self.D[i]
            self.W0[i] = P[2*i] + c*self.der[i]


def test_value(m, z, t, x, y):
    """Apply the two tensor contractions before eliminating the leading terms."""
    n, N = 2*m, 2*m+1
    s, r, U, V = x.x, y.x, x.sq, y.sq
    A, B = N*N*U, N*N*V
    delta, d, b = z-C(m), z-t*C(m), t/z
    zeta = z-C(m-1)
    h = 5*(1-3*b)/2
    K = D((2*n-1)*(2*n+1))/(n*(n-1))
    rho = delta*(z-t)/((z-1)*d)
    e = 3*rho*d*(1+1/z)/(2*(1-6*b)*K*zeta)

    def f(Ds, Ps):
        f0 = Ds[m]+delta*Ps[n]
        f2 = Ds[m-1]+zeta*Ps[n-2]
        return f0, (1-e)*f0+e*(1-h*V)*f2

    # H(P_n), H(P_{n-2}) from the difference of adjacent derivatives.
    PH = {2*i: (x.D[i]-x.D[i-1])/(4*i+1) for i in (m-1, m)}
    f0, Fs = f(x.der, x.P)
    X0, X = f(x.D, PH)
    Fr = t*y.der[m] + d*(y.P[N]/r if r else y.der[m])
    E1 = 1 - 2*h*V/(3*(1-b))
    corr = (1-b)*s*x.P[N]*y.beta*(delta-e*zeta*K*U*E1)

    def T(H, value, J, other, F):
        return H*other + (X*value-F*H)*J

    base = corr+rho*T(x.D[0], 1, y.D[m], y.der[m], Fr)
    a = base+T(x.D[m], x.der[m], y.D[0], 1, Fs)
    a -= rho*d/(z-t*C(m-1))*T(x.D[0], 1, y.D[m-1], y.der[m-1], Fr)
    b2 = base+(2*n+1)/zeta*T(X0, f0, y.D[0], 1, Fs)
    for i in range(1, m):
        j = m-i
        coeff = delta*(z-t)*(4*j+1)
        a += coeff*T(x.D[i], x.der[i], y.W[j], y.W0[j], Fr)/((z-C(i))*(z-t*C(j-1)))
        b2 += coeff*T(x.W[j], x.W0[j], y.D[i], y.der[i], Fs)/((z-t*C(i))*(z-C(j-1)))
    Z = (1-b)*s*x.P[N]*(delta-e*zeta*K*U*E1)-rho*d*x.D[0]
    adjust = U*Z*d*V*(Fr-Fs)/(N*N*y.L2*(t+d))
    return ((A+2)*a+(B+2)*b2+(4+A+B)*adjust)/((24+A+B)*(1+5*t/d))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    folder = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
    count, worst, ratio = 0, D(0), D(0)
    for m, axes, pars, err, computed in read_samples(folder):
        z, t = spectral(m, pars)
        scale = (1-D(1)/(2*m+1)**2).sqrt()
        horizontal = [Axis(m, s, z, D(1), False) for s in axes[0]]
        vertical = [Axis(m, r*scale, z, t, True) for r in axes[1]]
        expected = [test_value(m, z, t, x, y) for x in horizontal for y in vertical]
        for value, result in zip(expected, computed, strict=True):
            diff = abs(value-result)
            assert diff < err, (m, pars, value, result, err)
            worst = max(worst, diff)
            ratio = max(ratio, diff/err)
            count += 1
    print(f"PASS {count} samples, largest discrepancy {worst:.3g}, largest fraction of err {ratio:.3g}")


if __name__ == "__main__":
    main()
