"""Independent decimal upper sums for the two chord bounds and Lambda."""
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import generate, safe  # Only the inputs to the comparison.

def cells():
    # Exact dyadics. Endpoints and their squares need at most 268 places.
    with localcontext() as ctx:
        ctx.prec = 300
        small = [(64 + j) * D(2) ** (-i - 6)
                 for i in range(128, 1, -1) for j in range(64)]
        grid = small + [D('.5')] + [1-z for z in reversed(small)]
        assert (grid[0], grid[-1]) == (D(2)**-128, 1-D(2)**-128)
        for a, h in zip(grid, grid[1:]):
            l = 1-a
            yield h, l, h-a, 1-h*h, 1-a*a, 1-l*l, 1-(1-h)**2

def secants(grid, u, v):
    with localcontext() as ctx:
        ctx.prec = 40
        ctx.rounding = ROUND_FLOOR
        # For square roots Decimal uses nearest. Move one unit outwards.
        denom = 2*(v*(1-v)).sqrt().next_minus() if v < 1 else 0
        def factor(d):
            ctx.rounding = ROUND_FLOOR
            x, y = 1-u+u*d, 1-v+v*d
            z = (x.sqrt().next_minus()+y.sqrt().next_minus())
            bot = x*y*z*z
            ctx.rounding = ROUND_CEILING
            return (v-u)*(v-u)/bot, x, y
        ctx.rounding = ROUND_CEILING
        e = 1 if v <= D('.5') else (min(16, 1/denom) if v < 1 else 16)
        c1 = D('1.8')*(min(256, 1/(1-v)) if v < 1 else 256)
        fixed = loose = other = D(0)
        for h, l, dx, j, J, k, K in grid:
            wave = l.sqrt().next_plus()
            r, _, _ = factor(j)
            z = (wave / k).sqrt().next_plus()
            first = h*h*min(6*z, D('8.4')*wave/k)
            second = D('2.88')*(2+c1*J)*h*wave/k
            def third(q):
                return 4*l*(2*h*h+J*q)/k/k
            q = D('1.44')*h
            fixed += dx*r*(first+second+third(min(q, D('460.8')*h*h)))
            loose += dx*r*(first+second+third(q))
            s, x, y = factor(k)
            p = 2*l*(1+l*l*(u/x+2*v/y))
            val = min((D('4.2')+D('2.2')*K*e)*wave, D('4.2')*e*K)
            val += 4*l*min(2, D('4.2')*h*e)
            other += dx*s/j*(2*val+D('5.76')*h*l*l*wave+4*h*h*p)
        assert fixed <= loose
        assert max(loose,other)*D('1.000001')+D('.0001') < D('.06')
        return fixed, loose, other

def check_lambda(v):
    with localcontext() as ctx:
        # All numerator and denominator operations before division are exact.
        ctx.prec = 90
        ctx.rounding = ROUND_CEILING
        right = [D(i)/2048 for i in range(1,2049)]
        upper = sum(2*v*h/(1-v*(1-h)**2)/(1+h-D(1)/2048)**2
                    for h in right)/2048
        assert D.from_float(float(safe(float(v))))+upper <= 1

if __name__ == "__main__":
    assert __debug__
    grid = list(cells())
    anchors = [D.from_float(t) for t in generate()]
    assert anchors[0] == 0 and anchors[-1] == 1
    # Integrate 1e5(h^(-1/2) + l^(-3/4)) on the two deleted intervals.
    assert 10**5*(2*2**64+4*2**96+4)*10000 < 2**128
    checks = []
    for u, v in zip(anchors, anchors[1:]):
        assert u < v and (2**20*v)%1 == 0
        check_lambda(v)
        checks.append(secants(grid,u,v))
    print('PASS',len(checks),'intervals of',len(grid),'cells each')
    print('Retained maxima, corrected (2), loose (2), (3)')
    print(*(max(col) for col in zip(*checks)))
