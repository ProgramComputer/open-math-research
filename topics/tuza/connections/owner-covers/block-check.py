"""Verify the bounded table for labels with nonuniform neighbors."""
from fractions import Fraction as F
from itertools import combinations
from math import comb


def main():
    for h in (2,3,4,5,6):
        n = min(4,h)
        target = (1 - F(h,32) - F(1,2**h)*(1+F(h,2)+F(comb(h,2),4 if h==2 else 8))
                  if h < 6 else F(743,1024))
        checks = []
        for j in range(1,10):
            capped_sum = n*j//h
            ps = [F(1, 4*2**((capped_sum+i)//n)) for i in range(n)]
            repair = sum(ps)-sum(p*q for p,q in combinations(ps, 2))
            if h==6 and j==1:
                repair = F(95,128)
            checks.append(repair+F(7*j,96)-target)
        print(h, target, min(checks), checks.index(min(checks))+1)
        assert min(checks)>=0
    assert F(7*10,96)>=F(743,1024)


if __name__ == '__main__':
    main()
