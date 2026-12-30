"""Independent finite checks for the contraction proof, Python 3 standard library."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

slopes = tuple(map(F, ('-99/100','-4/5','-1/3','0','1/3','4/5','99/100')))
N = 12

def lower_word(n, k):
    return tuple((i+1)*k//n - i*k//n for i in range(n))

def cycle(w, a, b):
    """Directly compose the maps around a closed orbit and return W and R sums."""
    # Use a common denominator and integer operations until final division.
    da, db = a.denominator, b.denominator
    an, bn = a.numerator, b.numerator
    num, den, mul = 0, 1, 1
    for z in w:
        if z:
            num *= an
            den *= da
            mul *= an
        else:
            num = bn*num+(db-bn)*den
            den *= db
            mul *= bn
    initial = num
    den -= mul
    s = t = 0
    for z in w:
        if z:
            s += num
            num, rest = divmod(an*num, da)
        else:
            t += den-num
            num, rest = divmod(bn*num+(db-bn)*den, db)
        assert not rest
    assert initial == num
    return F(s, den), F(t, den)

@lru_cache(None)
def direct(n,k,a,b):
    return cycle(lower_word(n,k),a,b)[0]

def check():
    words = [(w, sum(w)) for n in range(1,N+1) for w in product((0,1), repeat=n)]
    counts = [0,0,0]
    for a,b in product(slopes,repeat=2):
        for w,k in words:
            n = len(w)
            s,t = cycle(w,a,b)
            assert (1-a)*s==(1-b)*t and s>=0
            if min(a,b)>0:
                counts[0] += 1
                assert s <= direct(n,k,a,b)
            elif max(a,b)<=0:
                counts[1] += 1
                assert s <= min(n-k,k)*direct(2,1,a,b)
            else:
                counts[2] += 1
                z, f, g, score = (1,a,b,s) if a<=0 else (0,b,a,t)
                idx = [j for j,c in enumerate(w) if c==z]
                lengths = [((j-idx[i-1]-1)%n)+1 for i,j in enumerate(idx)]
                assert not idx or sum(lengths)==n
                assert score<=sum(direct(m,1,f,g) for m in lengths)
                if not z:
                    for m in set(lengths):
                        assert cycle(lower_word(m,m-1),a,b)[1]==direct(m,1,f,g)
    print('positive, nonpositive, mixed orientation, total:', *counts, sum(counts))

def check_normalization():
    # Sample stochastic matrices at all combinations of quartile-grid entries.
    grid = [F(k,4) for k in range(5)]
    maps = [(l,h-l,l/(1-h+l)) for h,l in product(grid,repeat=2) if abs(h-l)<1]
    count = 0
    for (l,a,u),(v,b,z) in product(maps,repeat=2):
        if u==z: continue
        d = z-u
        for s,t in product((-3,0,2),repeat=2):
            A,B = 7+s*u, -2+t*z
            lam = d*(s-t*(1-a)/(1-b))
            for p in grid:
                x = (p-u)/d
                for w in (0,1):
                    y = ((l+a*p if w else v+b*p)-u)/d
                    assert y == (a*x if w else 1-b+b*x)
                    true_reward = 7+s*p if w else -2+t*p
                    assert true_reward - t*d/(b-1)*(y-x) == (A+lam*x if w else B)
                    count += 1
    print('normalization checks:',count)

def image(x, use_w, a, b):
    return a*x if use_w else (1-b) + b*x

def check_positive_thresholds():
    """Close each rational rotation independently, then test feedback from trap points."""
    from math import gcd
    count = 0
    for a,b in product([v for v in slopes if v>0],repeat=2):
        for q in range(2,16):
            for p in range(1,q):
                if gcd(p,q)!=1:
                    continue
                w = lower_word(q,p)
                # The affine return map has slope a^p b^(q-p).
                x = F(0)
                for letter in w:
                    x = image(x,letter,a,b)
                x /= 1 - a**p*b**(q-p)
                orbit = []
                for letter in w:
                    orbit.append(x)
                    x = image(x,letter,a,b)
                assert x == orbit[0]
                order = sorted(range(q),key=lambda i: i*p%q)
                states = [orbit[i] for i in order]
                assert all(x<y for x,y in zip(states,states[1:]))
                z = states[q-p]  # phase 1-p/q
                assert 0 < z < 1
                assert all((x>=z)==letter for x,letter in zip(orbit,w))
                lo,hi = image(z,True,a,b),image(z,False,a,b)
                for start in (lo,(lo+z)/2,z,(z+hi)/2,hi):
                    x = start
                    pref = [0]
                    for _ in range(4*q):
                        assert lo <= x <= hi
                        letter = (x>=z)
                        pref.append(pref[-1]+letter)
                        x = image(x,letter,a,b)
                    for m in range(1,q+1):
                        blocks = [v-u for u,v in zip(pref,pref[m:])]
                        assert max(blocks)-min(blocks)<=1
                        if m<q:
                            assert min(blocks)>=m*p//q
                            assert max(blocks)<=(m*p+q-1)//q
                        else:
                            for r in range(q):
                                assert sum(abs(c-p) for c in blocks[r::q])<=1
                    count += 1
    print('positive-slope threshold trajectories:',count)

def check_gap_thresholds():
    """Test both bounds of the crossing interval, including a tight return at D."""
    count = 0
    for a in (v for v in slopes if v<=0):
        for b in (v for v in slopes if v>0):
            for gap in range(1,21):
                lo = b**gap*(1-a)/(1-a*b**(gap+1))
                hi = min(F(1),b**(gap-1)*(1-a)/(1-a*b**(gap-1)))
                assert 0 < lo < hi <= 1
                for D in (lo,(lo+hi)/2):
                    z = 1-D
                    for y in (b*D,(b+1)*D/2,D):
                        x = 1-y
                        assert x>=z
                        x = image(x,True,a,b)
                        for _ in range(gap):
                            assert x<z
                            x = image(x,False,a,b)
                        assert b*D<=1-x<=D
                        count += 1
    print('single-gap threshold returns:',count)

def check_alternating_thresholds():
    count = 0
    for a,b in product([v for v in slopes if v<=0],repeat=2):
        for j in range(-20,21):
            x = F(j,4)
            w = x>=F(1,2)
            x = image(x,w,a,b)
            assert (x>=F(1,2)) != w
            count += 1
    print('nonpositive threshold steps:',count)

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    assert cycle((0,1,0,1,1,1), -F(1,2), F(1,2))[0] / 6 == F(8,63)
    assert direct(6,4,-F(1,2),F(1,2)) / 6 == F(2,21)
    check_normalization()
    check()
    check_positive_thresholds()
    check_gap_thresholds()
    check_alternating_thresholds()
