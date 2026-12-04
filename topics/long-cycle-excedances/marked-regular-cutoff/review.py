"""Independent fixed-point and original-degree spot checks for PR #413."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import isqrt, factorial

U = 1 << 54
P = 33
H = Q(6, 5)
CENTER = {-1, 1}
POLES = tuple(range(2-P,P,2))


def up(value):
    num, den = Q(value).as_integer_ratio()
    return Q(-(-num*U//den),U)


def convolve(factors, width):
    row = {0: U}
    for factor in factors:
        p = {}
        for left, v in row.items():
            for i, a in enumerate(factor):
                right = left+i
                if right <= width:
                    p[right] = p.get(right, 0) + v*a
        row = {key: -(-value//U) for key, value in p.items()}
    return {key: Q(value,U) for key, value in row.items()}


def check(lo, hi):
    kmin = -(-600//hi)
    A = Q(isqrt(int(U*U*H*kmin/hi)),U)
    g0 = 1-Q(1,kmin)

    @cache
    def K(p, g):
        return up((1+H*(p*p-1)*g/(32*hi))**-16)

    tail = 2*P**3*K(P,g0)
    assert H*g0*(P*P+1)/(32*hi) >= 1
    J = (sum(K(p,g0) for p in POLES)+tail)/2
    e = Q(11,4)*J/A
    F = up((1-e/16)**-16)
    missingMass = Q(11,4)*tail/(2*A)
    missing = F*missingMass/(1-missingMass)

    def atoms(gap):
        return max(Q(hi,H)*gap*(gap/A)**(h-1)/factorial(h) for h in range(lo-1,hi+1))

    cost = [Q(0), tail*F, tail*F/A, tail*J*F/A**2, tail*atoms(J)]
    for a in POLES:
        factors = []
        gap = tail/2
        for p in set(POLES)-{a}:
            d = abs(p-a)
            gap += K(p,g0)/d
            coeffs = [U]
            for b in range(1,2*hi+1):
                v = (1 if b==1 else Q(1,2)+Q(1,kmin) if b==2 else Q(1,2*factorial(b-1)))
                c = v*K(p,max(1,b-1)-Q(1,kmin))/(A*d)
                coeffs.append(int(U*up(c)))
            factors.append(coeffs)
        row = convolve(factors,2*hi)
        for b, coeff in row.items():
            if b > 2*Q((hi-1)*kmin+1,kmin):
                continue
            g = max(1,lo-b)
            v = Q(4,7) if g>=2 else 1
            jump = Q(1,2*factorial(g)) if g>=2 else 1
            rho = K(a,g if b else hi)
            if a in CENTER:
                cost[0] += v*coeff if b else 0
            else:
                cost[1] += Q(abs(a))*v*coeff*rho
            cost[2] += jump*rho*coeff/A
        if a in CENTER:
            cost[0] += missing
        else:
            cost[1] += abs(a)*K(a,1)*missing
        cost[2] += K(a,1)*missing/A
        cost[3] += K(a,1)*gap*(sum(row.values())+missing)/A**2
        cost[4] += K(a,1)*atoms(gap)
    margin = Q(547,500) - sum(cost)
    print((lo,hi), 'millionths', tuple(-(-10**6*c.numerator//c.denominator) for c in cost),
          'margin', margin*10**6//1)
    return margin


def direct_marking():
    k = 3
    # Include both coincident regular-mark decompositions and all-atom choices.
    factors = ({0:Q(1),3:Q(1,2),4:Q(1,7),5:Q(1,9)},
               {0:Q(1),3:Q(1,3),4:Q(1,10),5:Q(1,8)},
               {0:Q(1),3:Q(1,4),4:Q(1,6),5:Q(1,11)})
    seen_atom = seen_multimark = False
    for t in range(16):
        regular = atom = marked = Q(0)
        for degrees in product(*factors):
            if sum(degrees) != t:
                continue
            term = Q(1)
            for f,d in zip(factors,degrees):
                term *= f[d]
            if any(d > k for d in degrees):
                regular += term
                seen_multimark |= sum(d>k for d in degrees)>1
            else:
                atom += term
        for i,f in enumerate(factors):
            rest = [g for j,g in enumerate(factors) if j != i]
            for degrees in product(*rest):
                d = t-sum(degrees)
                if d <= k or d not in f:
                    continue
                term = f[d]
                for g,j in zip(rest,degrees):
                    term *= g[j]
                marked += term
        assert regular <= marked
        if atom:
            assert t % k == 0
            h = t//k
            assert atom <= sum(f[k] for f in factors)**h/factorial(h)
            seen_atom = True
    assert seen_atom and seen_multimark


direct_marking()
assert check(4,5) > Q(162865,10**6)
assert check(5,6) > Q(85587,10**6)
pairs = {(n,k) for k in range(8,1000) for n in range(max(600,4*k),min(9999,6*k)+1)}
assert len(pairs) == 984900
assert not any((k>=1667 and 4*k<=n<=6*k) or
               (k>=1000 and 6*k<=n<=10*k) or
               (k>=625 and 10*k<=n<=16*k) or
               (k>=455 and 16*k<=n<=20*k) for n,k in pairs)
print(len(pairs), 'distinct pairs outside the four formal exclusions')
