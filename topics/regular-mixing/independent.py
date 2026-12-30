"""Finite corroboration of the anonymous manuscript. Python 3, no external modules."""
from fractions import Fraction as Q
from itertools import product
from math import gcd


def orbit(word, rules):
    """Each rule gives the first column of a transition matrix and its reward vector."""
    def step(p, rule):
        (m, n), (r, s) = rules[rule]
        return m*p + n*(1-p), r*p + s*(1-p)
    def lap(p):
        for rule in word:
            p, _ = step(p, rule)
        return p
    start = lap(Q(0))/(1 + lap(Q(0)) - lap(Q(1)))
    p = start
    total, pre = Q(0), []
    for rule in word:
        pre.append(p)
        p, reward = step(p, rule)
        total += reward
    assert p == start
    return total / len(word), pre


def examples():
    half = Q(1, 2)
    mixed = {'1': ((0, half), (1, -half)), '0': ((1, half), (0, 0))}
    for word, value, nums in [
            ('010111', Q(8, 63), [10, 8, -4, 2]),
            ('011011', Q(2, 21), [12, -6, 12, -6])]:
        reward, pre = orbit(word, mixed)
        assert reward == value
        assert [(3*p-1)/2 for p, letter in zip(pre, word) if letter == '1'] == [Q(i,21) for i in nums]
    positive = {'1': ((half, 0), (1, 0)), '0': ((1, half), (0, 0))}
    assert orbit('01', positive) == (Q(1,3), [Q(1,3), Q(2,3)])
    # A scope check for the standing sign restriction in section 4.
    negative = dict(positive)
    negative['1'] = ((half, 0), (-1, 0))
    assert orbit('0011', negative)[0] == Q(-3, 10)
    assert orbit('0101', negative)[0] == Q(-1, 3)
    print('Original-coordinate examples passed')


def gap_residuals():
    count = 0
    for a, b, gap, j in product([Q(-999,1000), Q(-7,13), Q(-1,100), Q(0)],
                                [Q(1,11), Q(3,7), Q(999,1000)], range(27), range(19)):
        old = a + (1-a)*j/18
        new = a*old
        for _ in range(gap):
            new = b*new + (1-b)
        phi = (1-b**gap)/(1-a*b**gap)
        delta = old-new
        potential = a/(2*(1-a)) * ((1-new)**2 - (1-old)**2)
        num, den = 1+a-a*(new+old), 1-a-a*delta
        assert num > 0 and den > 0
        residual = a*delta**2*num/(2*(1-a)*den)
        assert new-phi == potential + residual
        assert residual <= 0 and (residual == 0) == (a == 0 or new == old)
        count += 1
    print('Mixed-slope one-gap identities', count)


def gap_crossing():
    count = 0
    for a, b, gap in product([Q(-999,1000), Q(-1,7), Q(0)],
                             [Q(1,11), Q(7,13), Q(999,1000)], [1,2,5,17,31]):
        lo = b**gap * (1-a) / (1-a*b**(gap+1))
        hi = b**(gap-1) * (1-a) / (1-a*b**(gap-1))
        assert 0 < lo < hi <= 1
        for d in [lo, (lo+4095*hi)/4096]:
            z = 1-d
            # The full interval of x after crossing, closed at both ends for a stronger check.
            small, large = a*(1-b*d), a*z
            for _ in range(gap):
                assert small <= large < z
                small, large = b*small + (1-b), b*large + (1-b)
            assert z <= small <= large < 1-b*d
            # An initial law outside the fixed-point span enters the crossing interval.
            for x in [Q(-2), Q(3)]:
                if x >= z:
                    x = a*x
                # At the slowest rate, 0.999^4096 < 0.02.
                for _ in range(4096):
                    if x >= z:
                        break
                    x = b*x + (1-b)
                assert z <= x < 1-b*d
            count += 1
    print('Mixed-slope full crossing intervals', count)


def positive_blocks():
    sets = paths = 0
    for a, b in [(Q(1,13), Q(12,13)), (Q(9,10), Q(1,21)), (Q(8,9), Q(9,10))]:
        for q in range(2, 13):
            for p in range(1, q):
                if gcd(p,q) != 1:
                    continue
                # Evaluate the entire infinite past by summing its periodic series.
                ds = [((r*q-p)//p + 1) for r in range(1,p+1)]
                z = 1 - (1-a) * sum(a**i*b**(j-i-1) for i,j in enumerate(ds)) / (1-a**p*b**(q-p))
                assert 0 < z < 1
                # Propagate every initial point of K by exact affine images.
                # Each interval includes its lower endpoint. Keep the upper tie explicitly.
                left, right = a*z, 1-b+b*z
                branches = [(left, right, True, ())]
                for _ in range(3*q):
                    new = []
                    for l, h, closed, letters in branches:
                        if l < z:
                            new.append((b*l+1-b, b*min(h,z)+1-b, closed and h<z, letters+(0,)))
                        if h > z or (h == z and closed):
                            new.append((a*max(l,z), a*h, closed, letters+(1,)))
                    branches = new
                # Check every subblock count against the expected count at p/q.
                assert branches and all(len(w) == 3*q and left <= l <= h <= right for l,h,c,w in branches)
                assert all(l <= h and (l < h or c) for l,h,c,w in branches)
                deviations = set()
                for l, h, closed, letters in branches:
                    for i in range(len(letters)):
                        for j in range(i+1,len(letters)+1):
                            error = q*sum(letters[i:j]) - (j-i)*p
                            assert abs(error) <= q
                            if (j-i) == q and error:
                                deviations.add(error)
                    paths += 1
                assert len(deviations) <= 1
                sets += 1
    print('Positive-slope densities and pairs', sets, 'admissible block paths', paths)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    examples()
    gap_residuals()
    gap_crossing()
    positive_blocks()
