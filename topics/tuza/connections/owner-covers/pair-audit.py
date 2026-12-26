"""Independent checks of the two probabilistic inequalities and unit covers."""
from fractions import Fraction
from itertools import combinations
from math import comb


def check_units(n):
    edges = tuple(combinations(range(n), 2))
    triangles = [sum(1 << edges.index(e) for e in combinations(x, 2))
                 for x in combinations(range(n), 3)]
    covers = [s for s in range(1 << len(edges))
              if all(s & face for face in triangles)]
    count = 0
    for packing in combinations(triangles, n-3):
        if sum(packing).bit_count() != 3 * len(packing):
            continue
        req = sum(packing)
        while True:
            fee = sum((req & face).bit_count() >= 2 for face in packing)
            if not any(s.bit_count() <= 2 * len(packing) + fee and s & req == req
                       for s in covers):
                raise AssertionError((n, packing, req))
            count += 1
            if not req:
                break
            req = (req - 1) & sum(packing)
    print(f'K{n} packing/request tests {count}')


def add_request(law, flag, base):
    """Extend a histogram on the eight subsets by one independent draw."""
    new = [(base - 1) * n for n in law]
    for old, n in enumerate(law):
        new[old | flag] += n
    return new


def paying(law):
    return law[3] + law[5] + law[6] + law[7]


def check_fee():
    best = Fraction(-1)
    count = 0
    for n in range(1, 15):
        for a,b in combinations(range(n+2), 2):
            votes = a,b-a-1,n+1-b
            dist = [1]+[0]*7
            for edge, mult in enumerate(votes):
                for _ in range(mult):
                    dist = add_request(dist, 1 << edge, 4)
            rate = Fraction(paying(dist), n * sum(dist))
            if rate > best:
                best, witness = rate, votes
            count += 1
    if not best < Fraction(5, 72) or not 1 < 15 * Fraction(5, 72):
        raise AssertionError((best,witness))
    print('Cut fee',count,'ordered triples, maximum per mark',best,'at',witness)


def check_joint():
    # A multiset of the nine mark types, with labeled edges. Each histogram
    # counts words of independent uniform choices, without inclusion-exclusion.
    # For w = 6W compare slack/W after clearing the two denominators.
    count = 0
    best = None
    def extend(types, low, w, cut, all_marks):
        nonlocal count, best
        for code in range(low,9):
            group, rem = divmod(code,3)
            d = rem+1
            mass = w + 6//d
            c = add_request(cut, 1 << group, 4)
            a = add_request(all_marks, 1 << group, d)
            path = types + (code,)
            n = len(path)
            lhs = 44*paying(c)*sum(a) + 8*paying(a)*sum(c)
            den = sum(a)*sum(c)
            # Compare (3n - lhs/den)/(44 W) + 23/396.
            num = 3*n*den - lhs
            if best is None or num*best[1] < best[0]*den*mass:
                best = num,den*mass,path
            count += 1
            if n < 13:
                extend(path, code, mass, c, a)
    extend((), 0, 0, [1]+[0]*7, [1]+[0]*7)
    slack = Fraction(best[0]*6,44*best[1]) + Fraction(23,396)
    if count != comb(22,9)-1 or slack < 0 or 14*(Fraction(3,44)+Fraction(23,1188)) <= Fraction(13,11):
        raise AssertionError((count, slack))
    print('Joint fee', count, 'ordered arrays, minimum slack/W', slack,
          'at (edge, degree)', [(x//3,x%3+1) for x in best[2]])


if __name__ == '__main__':
    check_units(4)
    check_units(5)
    check_fee()
    check_joint()
