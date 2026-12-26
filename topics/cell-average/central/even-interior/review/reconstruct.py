"""Rational projection checks using monomial moments and endpoint kernels.

Compile only the arithmetic part of check.cpp. Compare its binary64 balls
with exact dyadic-input results, including the two removable axis limits.
This program does not run or replace the grid certificate.
"""
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path
import os
import subprocess
import tempfile


def combine(*terms):
    a = [F(0)] * max(len(q) for _, q in terms)
    for weight, q in terms:
        for i, v in enumerate(q):
            a[i] += weight * v
    return tuple(a)


@cache
def leg(j):
    # Rodrigues' formula, in increasing powers.
    a = [F(0)] * (j + 1)
    for k in range((j + 1) // 2, j + 1):
        a[2*k-j] = F((-1)**(j-k) * comb(j, k) * comb(2*k, j), 2**j)
    return tuple(a)


def derivative(a):
    return tuple(i*x for i, x in enumerate(a) if i)


def evaluate(a, x):
    v = F(0)
    for c in reversed(a):
        v = v*x + c
    return v


def dd(a, x):
    q = []
    v = F(0)
    for c in a[:0:-1]:
        v = v*x + c
        q.append(v)
    return tuple(reversed(q))


def moment(a, b=0, shift=0):
    return sum(a[i]*(F(1, i+shift+1)-b)
               for i in range(shift % 2, len(a), 2))


def Z(a, x):
    return -moment(dd(a, x))


def U(a, x, b):
    return (1-x*x)*moment(dd(a, x), b) - b*x*evaluate(a, x)


def C(i):
    return (2*i+1)*(i+1)


def reconstruct(n, t, slope, s, r, deriv):
    N, m = n+1, n//2
    M = C(m)
    delta = t*slope
    z = M + delta
    d, zeta = z-t*M, z-C(m-1)
    u2, v2 = 1-s*s, 1-r*r
    a, b = 1/z, t/z
    rho = delta*(z-t)/(d*(z-1))
    K = F((2*n+1)*(2*n-1), n*(n-1))
    h = F(5, 2)*(1-3*b)
    e = 3*rho*d*(1+a)/(2*(1-6*b)*K*zeta)
    D = [derivative(leg(2*i+1)) for i in range(m+1)]
    odd = leg(N)
    pn, zn = evaluate(odd, s), Z(odd, s)

    def phi(p):
        return -pn*U(p, s, a) - zn*u2*evaluate(p, s)

    # The differentiated second solution has an extra P_N/v^2 term
    # because the additive multiple of P_N is fixed at the point.
    po, zo = evaluate(odd, r), Z(odd, r)
    dz = po - v2*moment(dd(dd(odd, r), r))
    dp = evaluate(D[-1], r)
    assert po*dz - zo*v2*dp == 1
    if deriv:
        beta, v2gamma = -dp/d, -dz/d
    else:
        w = t*r*r + v2*(d/N)**2
        beta = (r*po - d*v2*dp/N**2)/w
        v2gamma = v2*(r*zo - d*dz/N**2)/w

    def psi(p):
        return -r*(beta*U(p, r, b) + v2gamma*evaluate(p, r))

    f0 = combine((1, D[-1]), (delta, leg(n)))
    f2 = combine((1, D[-2]), (zeta, leg(n-2)))
    fbar = combine((1-e, f0), (e, f2))
    f = combine((1, fbar), (-e*h*v2, f2))
    g = combine((t, (0,)+D[-1]), (d, odd))
    assert -beta*U(g, r, b) - v2gamma*evaluate(g, r) == 1
    assert g[0] == 0
    gg = evaluate(g[1:], r)
    fs = evaluate(f, s)
    diff = gg-fs
    # Expand the total-degree product kernel by inclusion and exclusion.
    # At t=0 only D_n(x) remains.
    terms = [(m, 0, F(1))]
    for i in range(m):
        for j, sign in ((m-i, 1), (m-i-1, -1)):
            terms.append((i, j, sign*delta*(z-t)/((z-C(i))*(z-t*C(j)))))

    phiD, psiD = list(map(phi, D)), list(map(psi, D))
    evD = [evaluate(p, s) for p in D]
    evR = [evaluate(p, r) for p in D]
    ends = [sum(p) for p in D]

    def tensor(l, k):
        return sum(v*l[i]*k[j] for i, j, v in terms)

    A, B = tensor(phiD, evR), tensor(evD, psiD)
    P, Q = tensor(phiD, psiD), tensor(evD, evR)
    pc = (tensor(phiD, ends)-phiD[-1])/z
    ap = (tensor(ends, psiD)-rho*psiD[-1])/z

    # Integrate the two low terms before using any bracket simplification.
    # D has even parity, so the term h*r*y of Delta_r g_3 vanishes.
    factors = [moment(q, b) for q in D]
    cubics = [(1-h*v2)*moment(q, b) + h*moment(q, b, 2) for q in D]
    ud = [U(q, s, a) for q in D]

    def bracket(p, fac):
        return U(p, s, a)*tensor(evD, fac)-evaluate(p, s)*tensor(ud, fac)

    E = v2*((1-e)*bracket(f0, factors) + e*bracket(f2, cubics))
    E -= (1-b)*delta*s*(1-evaluate(fbar, s)/z)

    # Add multiples of the two zero equations to the projected determinant.
    X = phi(f)
    lam = sum(f)/z
    assert lam == 1-e*h*v2
    core = A+X*B+E*pn*beta-fs*P
    w = rho/(t+d+rho)/(1+(n*r/2)**2)
    H = lam*(core-pc*diff)
    W = lam*(core-diff*P-w*phiD[0]*(diff+lam*Q))+X*ap*diff
    s1, s2 = (u2+F(1,n*n))*r*r, v2+F(1,n*n)
    value = (s1*H+s2*W)/(s1+s2)
    if (s, r) == (F(13, 32), F(11, 32)):
        # Compute the original determinant at these off-node points.
        # Remove the explicit terms in Q, G, and the corner discrepancy.
        def end(p):
            return sum(p[::2])

        def mul(p, q):
            out = [F(0)]*(len(p)+len(q)-1)
            for i, x in enumerate(p):
                if x:
                    for j, y in enumerate(q):
                        if y:
                            out[i+j] += x*y
            return tuple(out)

        def row(values):
            return combine(*[(v*values[i], D[j]) for i, j, v in terms])

        g3 = (0, 1-h, 0, h)
        y = (0, 1)
        H = row(evD)
        G = combine((1, g), (-(1-e)*evaluate(f0,s), y),
                    (-e*evaluate(f2,s), g3))

        def integ(fun):
            # Integrate the horizontal divided difference first.
            qx = row([fun(dd(p, s)) for p in D])
            gx = combine((-(1-e)*fun(dd(f0, s)), y), (-e*fun(dd(f2, s)), g3))
            return combine((1, mul(qx, dd(G, r))), (-1, mul(gx, dd(H, r))))

        ii, ee = integ(moment), integ(end)
        S = u2*v2*(moment(ii)-a*moment(ee)-b*end(ii))
        corner = -a*b*u2*v2*end(ee)
        Gr = evaluate(G, r)
        assert corner == -a*b*s*((tensor(ends, ends)-Q)*sum(G)
                                -r*(tensor(ends, ends)-end(H))*Gr)
        normalized = -(1-b)*delta*s*(1-evaluate(fbar,s)/z)

        # Terms that disappear at a common zero.
        V = lambda p: U(p, r, b)
        Us = lambda p: u2*moment(dd(p, s), a)
        Krow = row(ud)
        Wq = (a*s*V(g) - v2*((1-e)*Us(f0)*(1-b)
                             + e*Us(f2)*moment(dd(g3,r), b)) + b*r*r*Us(f))
        S0 = S - corner + normalized - Q*Wq + a*s*Gr*V(H)
        verify = pn*beta*S0 + pn*Gr*(v2gamma*evaluate(Krow,r)+beta*V(Krow))
        verify += Q*(-zn*u2+r*pn*v2gamma*U(f, s, a))
        assert core == verify

    return (e, beta, gg, phi(f0), phi(f2), pc, ap, A, B, P, Q, value)


PROBE = r"""
int main(){
    double T,H,S,R;
    int mode;
    while(std::scanf("%lf %lf %lf %lf %d",&T,&H,&S,&R,&mode)==5){
        Geometry x(S),y(R);
        Coef c(T,H);
        Left l(x,c);
        Right r(y,c,mode);
        Ball A,B,P,Q;
        for(int i=0;i<=m;i++){
            A=A+l.Phi[i]*r.L[i];
            B=B+x.D[i]*r.Y[i];
            P=P+l.Phi[i]*r.Y[i];
            Q=Q+x.D[i]*r.L[i];
        }
        for(auto p:{c.e,r.pp,r.gg,l.X0,l.X2,l.pc,r.ap,A,B,P,Q,val(x,y,l,r,c)})
            std::printf("%a %a ",p.c,p.r);
        std::printf("%a\n",root(T));
    }
}
"""


def cases():
    # Both formulas at 1/4. Slopes are deliberately independent of t.
    for i, t in enumerate(map(F, ("0","1/256","1/4","1/4","5/8","63/64","1"))):
        for x, y in ((0, 0), (0, 13), (17, 0), (32, 32), (13, 11),
                     (31, 32), (32, 1), (7, 31), (29, 3)):
            yield t, F(8+(i+x+y)%40, 8), F(x,32), F(y,32), int(i<3)


def check_root(n, t, root):
    # Original end evaluation of the kernel, with no C++ interval code.
    m = n//2
    if not t:
        assert abs(root-1) < F(1,10**7)
        return
    for sign in (-1, 1):
        z = C(m)+t*(root+F(sign,10**7))
        lhs = sum(t*C(i)*C(j)/((z-C(i))*(z-t*C(j))) * v
                  for i in range(m+1)
                  for j, v in ((m-i, 1), (m-i-1, -1)) if j>=0)
        assert sign*(lhs-1)<0


def main():
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled")
    code = (Path(__file__).resolve().parents[1]/'check.cpp').read_text()
    source = code[:code.index("struct Grid")] + PROBE
    samples = list(cases())
    data = "".join(" ".join(float(q).hex() for q in c[:4])+f" {c[4]}\n"
                   for c in samples)
    names = "e beta gg X0 X2 pc ap A B P Q val".split()
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder)/"probe"
        for n in range(18, 31, 2):
            subprocess.run([os.environ.get("CXX", "clang++"), "-std=c++17",
                            "-O3", "-ffp-contract=off", f"-DORDER={n}", "-x",
                            "c++", "-", "-o", exe], input=source, text=True,
                           check=True)
            lines = subprocess.check_output([exe], input=data, text=True).splitlines()
            assert len(lines) == len(samples)
            for line, c in zip(lines, samples):
                numbers = [F(float.fromhex(k)) for k in line.split()]
                assert len(numbers) == 2*len(names)+1
                check_root(n, c[0], numbers.pop())
                expected = reconstruct(n, *c)
                for name, v, mid, rad in zip(names, expected, numbers[::2], numbers[1::2]):
                    assert abs(v-mid)<=rad, (n, c, name, v, mid, rad)
            print(f"PASS n={n}  {len(samples)} exact inputs, {len(names)} ball checks each")
    print("PASS 49 additional direct determinant comparisons")


if __name__ == "__main__":
    main()
