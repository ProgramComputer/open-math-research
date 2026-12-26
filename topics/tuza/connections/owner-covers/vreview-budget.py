"""Independent exact checks of reduction, witness scores and strictness.

This script counts admissible reduced types by pair sums and evaluates
the five reported minimizing faces with rational numbers. The two full
enumerations are supplied separately in mixed-prices.py and mixed-recount.py.
"""
from bisect import bisect_right
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import prod


if not __debug__:
    raise RuntimeError("Enable assertions.")

q, t, p = Q(137, 2000), Q(11, 100), Q(3, 4)
r = {0: Q(0), 2: Q(0), 3: Q(5, 32), 4: Q(1, 2),
     5: Q(1, 2), 6: Q(1, 2), 7: Q(1)}
sizes = (2, 3, 4, 5, 7)


def donor(s):
    return Q(86 if s == 2 else 79, 1000)


@cache
def menu(s, cap):
    # Direct geometric sums of the integrated omission and cancellation terms.
    pairs = {}
    for d in range(1, min(s-1, cap)+1):
        for f in range(d+1):
            l = d-f
            M = sum(p**j for j in range(f+1)) / (4*(f+1))
            K = sum(p**j / 2**(f-j) for j in range(f+1)) / (4*(f+1))
            B = M*p**l - q + l*(Q(7, 64)-donor(s))
            pairs[f,l] = B, K/2**l
            if f > 0 and d > 1:
                assert all(x <= y for x,y in zip(pairs[f,l], pairs[f-1,l]))
    assert min(pairs.values())[0] >= Q(1, 20)
    return tuple(pairs.values())


def bounds(sizes, cap, positive=False):
    out = []
    for s in sizes:
        debit = r[s]/s + (1-r[s])*t*t
        assert debit <= Q(1, 7)
        unit = min(menu(s, cap))[0]
        for n in range(1, 29):
            allowance = min(q, donor(s)-p**n/24)
            assert allowance > 0 and (n == 1 or allowance > Q(1, 20))
            for g in range(int(positive), n+1):
                out.append(g*unit+(n-g)*allowance-debit)
    return sorted(out)


def subset_count(two, one=None):
    # No per-slot deletion. Sum the number of choices for the third
    # entry by binary search. Identical prices retain their multiplicities.
    total = 0
    for i,x in enumerate(two):
        if 2*x+(one if one is not None else two)[0] > 1:
            break
        for j in range(i, len(two)):
            y = two[j]
            room = 1-x-y
            if one is not None:
                if room < one[0]:
                    break
                total += bisect_right(one, room)
            else:
                if room < y:
                    break
                total += bisect_right(two, room, lo=j)-j
    return total


def score(face, caps):
    # Direct expectations over prepaid subsets and all initial active sets.
    I = set(range(3))
    S = [p**n for s,n,g in face]
    F = [p**(n-g)/2**g for s,n,g in face]
    rho = [r[s] for s,n,g in face]
    extra = Q(0)
    cancel, late, select = ([Q(0) for i in I] for _ in range(3))
    masks = [{i for i,a in enumerate(bits) if a} for bits in product([0,1], repeat=3)]
    for J in masks:
        prob = prod(rho[j] if j in J else 1-rho[j] for j in I)
        if not prob:
            continue
        for active in masks:
            chance = prod(1-F[j] if j in active else F[j] for j in I)
            fee = (len(active)-1-int(bool(active & J)) if J else int(len(active)>=2))
            extra += prob*chance*fee
        for i,(s,n,g) in enumerate(face):
            if not s:
                continue
            j,k = sorted(I-{i})
            if not J:
                bonus = F[k]*(1-F[j]-face[j][2]*F[j]/4)
                bonus += F[j]*(1-F[k]-face[k][2]*F[k]/4)
                cancel[i] += prob*2*F[i]*bonus
                late[i] += prob*S[i]/24*(1-F[j]*F[k]/2)
                L = max((F[j]+F[k])/2, F[j]*(not face[k][0]), F[k]*(not face[j][0]))
                select[i] += prob*(1-S[i])*L
            elif i in J:
                f = prod(F[j] for j in J-{i})
                w = prod(S[j] for j in J-{i})
                cancel[i] += prob*F[i]*(2-f-w)
                late[i] += prob*S[i]/24*(1-f*Q(1, 1 if len(J)==1 else 3))
            else:
                cancel[i] += prob*2*F[i]
                late[i] += prob*S[i]/24
    margin = -extra
    for i,(s,n,g) in enumerate(face):
        if not s:
            margin += q*n
            continue
        margin += min((n-g-z)*q+z*(donor(s)-late[i]) for z in range(int(not g),n-g+1))
        margin += g*min(b+k*cancel[i] for b,k in menu(s,caps[i]))
        margin -= r[s]/s
        if r[s] < 1:
            v = min(2*t,select[i]/(1-r[s]))
            margin += (1-r[s])*(2*t*v-t*t-v*v/s)
    return margin


def strict_cases():
    # Single fixed slot. The ordinary excess has its maximum at count five.
    assert p**4/4 > q > p**5/4
    fixed = 1-2*(1-p**5-5*q)-Q(1, 7)
    large = Q(29, 20)-Q(3, 7)-1
    no_demand = Q(1, 4)-2*q
    assert min(fixed, large, no_demand) > 0
    print("Fixed, large, no-demand gaps", fixed, large, no_demand)
    # Check existence of a minimum unit cover containing any prescribed edge.
    for n in [4,5]:
        edges = set(combinations(range(n),2))
        triangles = [set(combinations(tri,2)) for tri in combinations(range(n),3)]
        def covers(k):
            return [set(choice) for choice in combinations(edges,k)
                    if all(set(choice) & tri for tri in triangles)]
        minimum = 2*(n-3)
        assert not covers(minimum-1)
        family = covers(minimum)
        assert set.union(*family) == edges
        print("K"+str(n),len(family),"minimum covers, every edge available")


if __name__ == "__main__":
    strict_cases()
    ordinary = [q*n for n in range(29)]
    low = bounds(sizes,2)
    numbers = [
        subset_count(ordinary),
        subset_count(ordinary,bounds((2,3,4,5,6),5)),
        subset_count(bounds(sizes,3),ordinary),
        subset_count(low),
        subset_count(low,bounds((4,5,7),3,True))
    ]
    examples = [
        ([(0,0,0)]*3,[0]*3,147,Q(0)),
        ([(2,2,0),(0,3,0),(0,3,0)],[5,0,0],8192,Q(5414323,1310720000)),
        ([(4,2,2),(4,2,2),(0,5,0)],[3,3,0],127495,Q(134689289,10485760000)),
        ([(3,2,1),(3,2,1),(3,2,2)],[2]*3,546259,Q(11320151594957,687194767360000)),
        ([(4,2,2),(3,2,2),(3,2,2)],[3,2,2],932886,Q(107638434121,12884901888000))
    ]
    for n,(face,caps,count,witness) in zip(numbers,examples):
        actual = score(face,caps)
        assert n == count and actual == witness
        print("Admissible triples and witness margin",n,actual)
