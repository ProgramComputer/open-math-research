"""Independent checks on the compact sign test. Python 3.11+ and Clang 21."""

from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import re
import subprocess
import tempfile
import sys

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
getcontext().prec = 35
ROOT = Path(__file__).resolve().parent.parent
CODE = (ROOT / 'compact.cpp').read_text()


def check_constants():
    # Harmonic bounds on the sums of K, K A and K T.
    N = 257
    assert 5 * Q(N * (N + 1) // 2 + 6, 2 * N**2) < Q('1.26')
    h = sum(Q(1, k) for k in range(2, 4730))
    assert Q('1.26') * h < 11
    assert Q('1.26') * (1 + 2*h) < 24
    assert Q('1.26') * (Q(9459, 2) + h) < 6000
    assert (Q('1.063')**30 / factorial(30)) < Q('1e-29')
    assert sum(Q(comb(2*i, i), 4**i) for i in range(2, 11)) < Q('2.21')
    # Coefficient masses in the two norms.
    val = [2*24 + 4*11, 410*24 + Q('1.5')*6000]
    err = [7*24 + 8*6000 + 8*11, 440*24 + Q('1.6')*6000]
    eps = Q('1e-10')
    row, row_err = [Q('1.5'), Q('.51')], [Q('1.5'), Q('4.2')]
    mass = sum(a*b for a, b in zip(val, row))
    assert mass < 10000
    # The cross coefficient alone has weight one half in the norm.
    assert Q('1.5')*val[0]*2 + Q('.51')*(273*24 + 6000) < 10000
    loss = sum(e*r + s*(a + eps*e) for a, e, r, s in zip(val, err, row, row_err))*eps
    assert loss < Q('.000017')
    assert 6*loss < Q('.00015')
    assert 36*loss + Q('1e-5') < Q('.00065')
    assert Q('5.74')/N * (Q('.474') + Q('2.15')) < Q('.06')
    assert Q('5.74')/(2*N-1) < Q('.012')
    assert 19*Q('.8')/N**2 < Q('.0003')
    assert 6*eps*11*Q('5.74')/(2*N-1)*(3 + Q('4.2')*N) < Q('1e-6')
    assert Q('.00065')*Q('.072') + Q('.0003')*(
        36*2*Q('1.5')*(18841+20161)*eps + Q('.00001')) + Q('.000002') < Q('.0001')
    assert Q('.00015') + Q('.00065') + Q('.0001') + Q('.00001') < Q('.002')
    print('coefficient and arithmetic budgets passed')


def boxes(name):
    body = re.search(r'vector<Box> '+name+r'=(.+);', CODE).group(1)
    return [(D(b), D(h), int(k)) for b,h,k in
            re.findall(r'\{([0-9.]+),([0-9.]+),([0-9]+)\}', body)]


def audit_grid():
    # Count touched corners by visiting each intersecting elementary cell.
    total, terms = 0, 0
    records = []
    for lo, hi, xname, yname in [(128,255,'cols','rows'), (256,4729,'wideX','wideY')]:
        count, lanes = 0, 0
        for x, h, a in boxes(xname):
            for y, k, b in boxes(yname):
                if x >= y + b*k:
                    continue
                count += 1
                needed = {(i+di, j+dj) for i in range(a) for j in range(b)
                          if x+i*h <= y+(j+1)*k for di in (0,1) for dj in (0,1)}
                tested = {(i,j) for i in range(a+1) for j in range(b+1)
                          if x+(i-1)*h <= y+(j+1)*k}
                assert needed <= tested
                # An odd last lane is included in the inner work count.
                lanes += sum(2 for i in range(a+1) for j in range(0,b+1,2)
                             if x+(i-1)*h <= y+(j+2)*k)
        print(lo, hi, 'boxes/order', count, 'padded corners/order', lanes)
        for m in range(lo,hi+1):
            total += count
            terms += lanes*m
            if m%32 == 31:
                records.append((m,total,terms))
    print('expected full sweep', total, 'boxes', terms, 'terms including padding')
    if len(sys.argv) == 2:
        lines = Path(sys.argv[1]).read_text().splitlines()
        assert len(records)+2 == len(lines)
        previous = D(1)
        for (m,b,t),line in zip(records,lines[:-2],strict=True):
            start = f'm={m} boxes={b} terms={t} margin='
            assert line.startswith(start)
            margin = D(line[len(start):].split()[0])
            assert D('.002') < margin <= previous
            previous = margin
        prefix = 'orders 128 4729 step 1 minimum '
        assert lines[-2].startswith(prefix)
        margin = D(lines[-2][len(prefix):].split()[0])
        assert D('.002') < margin <= previous + D('1e-9')
        assert f' terms {terms} rate ' in lines[-1]
        print('full log consistent', len(records), 'progress rows, minimum', margin)



def trig(angle):
    # Taylor series in ascending powers, evaluated in Decimal.
    t = -angle*angle
    s, c = angle, D(1)
    a, b = s, c
    for j in range(2, 42, 2):
        a *= t / (j*(j+1))
        b *= t / (j*(j-1))
        s += a
        c += b
    return s, c


def C(i):
    return (2*i+1)*(i+1)


def values(m, angle, column):
    N = 2*m + 1
    w, x = trig(angle/N)
    # Standard Legendre recurrence and P'_{k+1} - P'_{k-1} = (2k+1)P_k.
    p0, p = D(1), x
    derivative = [D(1)]
    for k in range(1, N):
        if k % 2 == 0:
            derivative.append(derivative[-1] + (2*k+1)*p)
        p0, p = p, ((2*k+1)*x*p-k*p0)/(k+1)
    f = w*derivative[m]/N
    # Two scalar solutions V_k = w p_k with respective terminal states
    # (h_N,q_N) = (1,0), (0,1). Recover h_k by differencing V.
    u1, v1, u2, v2 = D(0), w/N, D(1)/N, x/N
    arr = [None]*m
    for k in range(N-1, 2, -1):
        z1 = ((2*k+1)*x*v1 - (k+1)*u1)/k
        z2 = ((2*k+1)*x*v2 - (k+1)*u2)/k
        if k % 2:
            j = k//2
            h1, h2 = k*(z1-x*v1)/w, k*(z2-x*v2)/w
            if column:
                i = m-j
                K = D((C(m)+6)*(4*j+1))/((C(m)-C(i))*(C(m)-C(j-1)))
                a1, a2 = N*z1, N*z2
                T = N/(w*(C(m)-C(j)))
                b1, b2 = a1+T*h1, a2+T*h2

                def parts(U, V, W):
                    return (K*p*W, K*f*x*a1, -K*(p*x*a1+f*W), K*N*w*x*U, K*N*w*x*V)
                arr[i] = parts(a1, a2, x*a2-h1) + parts(b1, b2, x*b2)
            else:
                arr[j] = h1, h2, derivative[j]/N**2
        u1, v1, u2, v2 = v1, z1, v2, z2
    return arr


def norms(a):
    if len(a) == 3:
        p, q, d = map(abs, a)
        return p, d, p+q/2, d
    a,b,c,d,e,f,g,h,i,j = map(abs, a)
    return max(max(a,b)+c/2, max(f,g)+h/2), max(d+e/2,i+j/2), f, i


def samples(m, box, column):
    start, step, k = box
    # Direct indexing, no cyclic buffers. Fine grid runs from -10 to 4k+10.
    grid = {r:values(m,start+r*step/4,column) for r in range(-10,4*k+11)}
    coarse = [grid[4*r] for r in range(k+1)]
    bounds = [None]
    for i in range(1,m):
        vals = {r: g[i] for r,g in grid.items()}
        def maximum(it):
            return list(map(max, zip(*(norms(tuple(a)) for a in it))))
        v = maximum(vals[r] for r in range(0,4*k+1,4))
        err = maximum(((4*b-(4-r%4)*a-(r%4)*c)/4 for a,b,c in zip(
                       vals[r//4*4],vals[r],vals[r//4*4+4])) for r in range(4*k))
        d2 = maximum(((2*b-a-c)/4 for a,b,c in zip(vals[r-1],vals[r],vals[r+1]))
                     for r in range(4*k+1))
        d4 = maximum(((a-4*b+6*c-4*d+e)/16 for a,b,c,d,e in zip(
                       *(vals[t] for t in range(r-2,r+3)))) for r in range(-8,4*k+9))
        e = [a+b/2+D('2.21')*c for a,b,c in zip(err,d2,d4)]
        bounds.append((v,e,[a+b for a,b in zip(v,e)]))
    return coarse, bounds


def lower(a,b,c):
    if c >= 0:
        return min(a,b)
    return (a+b-((a-b)**2+c*c).sqrt())/2


def signs(m, column, row):
    # Sum K and L-K directly. Then take all allowed pairs of
    # independent suffix minima, and separately inspect all prefixes.
    k = [D(0)]*5
    diff = [D(0)]*5
    first, second = [], []
    for i in reversed(range(1,m)):
        z = column[i]
        a,b,c = row[i]
        for j, scale in enumerate((a,a,a,c,c)):
            k[j] += z[j]*scale
            diff[j] += (z[j+5]-z[j])*scale
        for array, out in ((k,first),(diff,second)):
            p,q,r,s,u = array
            out.append((lower(p+s,q,r+u), min(s,0)+min(u,D(0))/2))
    f1 = f0 = d1 = d0 = D(0)
    for (a,b),(p,q) in zip(first,second):
        d1,d0 = min(d1,p),min(d0,q)
        f1,f0 = min(f1,a+d1),min(f0,b+d0)
    p = q = r = g1 = g0 = D(0)
    for i in range(1,m):
        x,_,_,y,_ = column[i][5:]
        a,b,c = row[i]
        p += x*a
        q += x*b
        r += y*c
        score = lower(p,D(0),q)
        g1,g0 = min(g1,score+r),min(g0,score)
    return f1,f0,g1,g0


def leading(N, x, y):
    def one(box):
        b,h,k = box
        a = max(D(1),N*trig(b/N)[0])
        W, X = trig((b+k*h)/N)
        P = D('.8')/a.sqrt()
        d = min(1,P*((2*a+1)/(2*a-1)).sqrt())/X
        j = min(1,D('1.83')/a.sqrt())
        Z = min(D('1.254')/D(N).sqrt(), W**2*(D('1.254')/a.sqrt()+P*(2*N/a).ln()))
        return W,X,P,d,j,Z
    V, xc, p, dc, jc, zc = one(x)
    U, xr, pr, dr, jr, zr = one(y)
    M,G = (1,1) if V <= D('.5') else (D('2.32'),D('1.39'))
    a = D(2)/N**2
    f = min((1+a)*dc*G+M*jc,
            dc*(6*V**2+3*a)+M*(V+D('1.254')*(2*N*V+1)*(N*V).sqrt()/N**2)/xc)
    l1 = D('.53')/N + 2*V**2*(1+a)*dc*zr + pr*f
    l2 = D('.51')/N + dr*(1+a)*(zc+p*(a+D('1.51')*V**2))+D('2.26')*p*V**2*jr
    def J(a,b):
        return D('5.74')*(D('.474')*a*a + D('2.15')*b*b)/N
    return xc,p,l1,l2,J(V,U),J(U,V)


def evaluate(m, x, y):
    N = 2*m+1
    xc,p,l1,l2,jf,jr = leading(N,x,y)
    columns, Cb = samples(m,x,True)
    rows, Rb = samples(m,y,False)
    size, err = [D(0)]*4, [D(0)]*4
    cf = cr = tilt = change = D(0)
    for i in range(1,m):
        j = m-i
        v,e,b = Cb[i]
        u,d,h = Rb[i]
        products = [a*c for a,c in zip(b,h)]
        for part in range(4):
            size[part] += products[part]
            err[part] += products[part]-v[part]*u[part]
        cf += sum(products[:2])/(C(m)-C(i))
        cr += sum(products[2:])/(C(m)-C(j-1))
        tilt += max(b[1],b[3])*h[2]
        K = D((C(m)+6)*(4*j+1))/((C(m)-C(i))*(C(m)-C(j-1)))
        change += K*(h[2]*p*2*i*N+h[3]*N*N)/(C(m)-C(j))**2
    lf = jf*size[1]+D('5.74')*cf+sum(err[:2])
    lr = jr*size[2]+D('5.74')*(cr+(1+jr)*change)+19*p*tilt/N**2+sum(err[2:])
    scores = [signs(m,a,b) for i,a in enumerate(columns) for j,b in enumerate(rows)
              if x[0]+(i-1)*x[1] <= y[0]+(j+1)*y[1]]
    f1,f0,g1,g0 = map(min,zip(*scores))
    def margin(one, zero, l, loss):
        return xc*(D('.3484')-D(3)/N-l)+min(one,zero+D('.6515')*xc)-loss
    return [margin(f1,f0,l1,lf),margin(g1,g0,l2,lr),l1,l2,lf,lr,
            f1,f0,g1,g0,*size,*err]


def compare():
    # Add diagnostics in a temporary copy. The computation is unchanged.
    fields = ['F','R','head.first','head.second','lf','lr','f','g','h','k']
    fields += [f'{name}[{i}]' for name in ('size','err') for i in range(4)]
    marker = 'double cost=min(F,R);'
    assert CODE.count(marker) == 1
    diagnostic = ('printf("compare %g %g' + ' %.17g'*len(fields) + '\\n", x.start, y.start,'
                  + ','.join(fields)+');')
    with tempfile.TemporaryDirectory() as temp:
        src, binfile = Path(temp)/'instrumented.cpp',Path(temp)/'checker'
        src.write_text(CODE.replace(marker,marker+diagnostic))
        subprocess.run(['clang++','-std=c++20','-O3','-ffp-contract=off','-I',ROOT,
                        src,'-o',binfile], check=True)
        for m, bx, by in [(128,198,198),(256,16,16),(4729,1,1)]:
            log = subprocess.check_output([binfile,str(m),str(m),'1'],text=True)
            line, = [l for l in log.splitlines() if l.startswith(f'compare {bx} {by} ')]
            actual = list(map(D,line.split()[3:]))
            x, = [z for z in boxes('cols' if m<256 else 'wideX') if z[0]==bx]
            y, = [z for z in boxes('rows' if m<256 else 'wideY') if z[0]==by]
            expected = evaluate(m,x,y)
            diff = max(abs(a-b) for a,b in zip(expected,actual,strict=True))
            print(m, bx, by, 'F %.10f R %.10f max diff %.3g' % (*expected[:2],diff),
                  flush=True)
            assert diff < D('1e-9')


if __name__ == '__main__':
    check_constants()
    audit_grid()
    compare()
