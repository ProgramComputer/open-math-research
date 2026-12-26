"""Independent exact tests of the two certificates. Run with assertions enabled."""
from fractions import Fraction as Q
from itertools import accumulate
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Enable assertions")


def boundroot(q):
    scale = 10**18
    a = isqrt(q * scale**2 // 1)
    return Q(a, scale), Q(a+1, scale)


def projection(steps):
    """Build each coordinate backwards from the cut, then check normal cones."""
    n = len(steps)
    s = list(accumulate(steps, initial=Q(0)))
    S = s[-1]
    r = sum(16*t < 15*S for t in s)
    assert S >= 8 and prod(h-1 for h in steps[:r]) >= Q(97, 100)
    lower = [[Q(0)]*(n+2) for _ in range(n+2)]
    negative = 0
    norm_hi = gap_lo = Q(0)
    for j in range(1, r+1):
        x = [Q(0)]*(n+2)  # Final list entry represents the minimizer.
        x[j] = Q(1)
        for t in reversed(range(j)):
            x[t] = x[t+1]/(1-steps[t])
        b = 1/(5*S/4-s[j])
        for t in range(j, n):
            x[t+1] = x[t]-b*steps[t]
        g = [(x[t]-x[t+1])/h for t,h in enumerate(steps)] + [b,Q(0)]
        lo, hi = boundroot(1/b)
        lo, hi = lo/abs(x[0]), hi/abs(x[0])
        norm_hi += hi*x[0]**2
        gap_lo += lo*(x[n]*g[n] - g[n]**2/2)
        for t,gt in enumerate(g):
            for k,gk in enumerate(g):
                margin = (x[t]-gt)*(gt-gk)
                if margin < 0:
                    negative += 1
                lower[t][k] += min(lo*margin, hi*margin)
    assert negative and min(map(min, lower)) >= 0
    assert 2*(S+boundroot(S)[0])*gap_lo > norm_hi
    return (n+2)*(n+1), negative


def decomposition(steps):
    """Expand the full second-average residual on unrestricted scalar data."""
    n = len(steps)
    s = list(accumulate(steps, initial=Q(0)))
    S = s[-1]
    r = sum(16*t < 15*S for t in s)
    assert S >= 128 and prod(h-1 for h in steps[:r]) < Q(97, 100)
    tau = [S-z for z in s]
    end = sum(4*t > 3*tau[r] for t in tau)
    start = range(r, end)
    rho = [h*(2-h) for h in steps]
    a = [h/(s[end]-s[r]) if i in start else Q(0) for i,h in enumerate(steps)]
    w = [h+(Q(9,8)*h*sum(a[:i+1])-tau[i]*a[i])/40
         for i,h in enumerate(steps)]
    c = Q(959,960)
    assert sum(rho[:r]) > Q(1,20) and min(w) > 0
    m1hi = (1+boundroot(1+4*S*Q(20001,20000))[1])/2
    assert sum(w) + boundroot(c)[0]*m1hi > m1hi**2
    for seed in (0,1,7):
        indices = range(n+1)
        g = [Q((3*i*i+seed*i+1)%17-8,7) for i in indices]
        u = [Q((2*i+seed*3)%19-9,11) for i in indices]
        x = list(accumulate((-h*z for h,z in zip(steps,g)), initial=Q(seed,3)))
        y = [a-b for a,b in zip(x,g)]
        def slack(i,j):
            return u[i]-u[j]-g[j]*(y[i]-y[j])
        delta = [(2*(slack(i,i+1)+slack(i+1,i))+(2-h)*(g[i]-g[i+1])**2)/h
                 for i,h in enumerate(steps)]
        d = [2*h*(g[i]*y[i]-u[i]) for i,h in enumerate(steps)]
        v = [b*z*z for b,z in zip(rho,g)]
        right = (sum(d)+sum(v[r:])+(sum(rho[:r])-Q(1,20))*g[r]**2
                 +sum(rho[i]*sum(delta[i:r]) for i in range(r)))
        for i in start:
            e = sum(2*steps[j]*slack(i,j)+v[j] for j in range(i,n))
            rem = ((x[i]+x[n]-2*y[i])**2/4 + e/2 + (3*x[i]/4-x[n])**2/3
                   + (sum(d[i:])+sum(v[i:]))/16)
            right += a[i]*(sum(delta[r:i])+rem)/20
        left = x[0]**2-c*x[n]**2-2*sum(z*b for z,b in zip(w,u))
        assert left == right
    return 3


if __name__ == '__main__':
    cases = [[Q(2)]*4,[Q(2)]*16]
    for n in (5,8,15,17,23):
        for j in range(n):
            h = [Q(2)]*n
            h[j] = Q(197,100)
            cases.append(h)
    for r in (10,15,22,31):
        h = [Q(2)]*r
        h[1],h[-1] = Q(199,100), 1+Q(97,99)
        tail = sum(h)/15
        parts = 1 if tail < 2 else 2 if tail < 4 else 3
        cases.append(h + [tail/parts]*parts)
    cases += [[Q(2)]*63+[Q(1)]*3, [Q(2)]*60+[Q(11,10),Q(2),Q(1)]]
    tests, failures = zip(*(projection(h) for h in cases))
    print("Schedules, support tests, negative scalar terms", len(cases), sum(tests), sum(failures))
    small = [[Q(1)]*128, [Q(1)]+[Q(2)]*64, [Q(2)]*59+[Q(19699,10000)]+[Q(2)]*6,
             [Q(199,100)]*100, [Q(1),Q(2)]*60, [Q(5,3),Q(3,2),Q(7,4)]*33]
    print("Full residual identities", sum(decomposition(h) for h in small))
