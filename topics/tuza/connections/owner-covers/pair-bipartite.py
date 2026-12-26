"""Exact finite inequalities for the conditional label argument."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, prod

points = [F(0), F(1,3), F(2,3), F(5,6), F(1)]
values = [0, 113, 247, 348, 500]  # 1000 times the charge


def bound(q):
    for i, y in enumerate(points[1:]):
        x = points[i]
        if x <= q <= y:
            a, b = values[i:i+2]
            return a + (q-x)*(b-a)/(y-x)
    raise ValueError(q)


def one_edge(types):
    def silent(coin):
        def chance(d,b,side):
            if coin == side:
                return F(1,1+b)
            return F(1,d) if b == 0 else 0
        return prod(1-chance(*x) for x in types)
    q = 1-F(1,2)*(silent(0)+silent(1))
    payment = sum({1: [500], 2: [350,350], 3: [258,90,57]}[d][b] for d,b,side in types)
    if payment < bound(q):
        raise ArithmeticError((types,q,payment,bound(q)))


def main():
    for a,b,c in product(points,repeat=3):
        if 1000*(a*b+a*c+b*c-2*a*b*c) > bound(a)+bound(b)+bound(c):
            raise ArithmeticError((a,b,c))
    print('125 triples of breakpoints passed')
    # The charge is at most 500. A degree-one owner or two degree-two
    # owners already pay it. Otherwise up to eight degree-three owners
    # suffice, and at most two if there is also a degree-two owner.
    count = 0
    types = list((3,b,s) for b,s in product(range(3),range(2)))
    for d2 in [()] + [((2,b,s),) for b,s in product(range(2),repeat=2)]:
        for n in range(3 if d2 else 9):
            for chosen in combinations_with_replacement(types,n):
                one_edge(chosen + d2)
                count += 1
    if count != comb(14,6) + 4*comb(8,6):
        raise ArithmeticError(count)
    print(count, 'single-edge cases passed')
    print('Maximum expected cost per active owner',F(13,8) + F(3*(258+180+57),4000))

if __name__ == '__main__':
    main()
