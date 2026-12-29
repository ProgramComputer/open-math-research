"""Exact finite checks for three alternatives. No packages beyond the standard library."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations

def pick(A, B):
    order = sorted(range(3), key=lambda a: (A[a], B[a]), reverse=True)
    x, y, z = order
    if (A[x], A[y], A[z]) == (4, 3, 2) and B[x] == 4:
        return y
    return x

def main():
    n = 9
    nprofiles = 0
    branches = Counter()
    for votes in combinations_with_replacement(permutations(range(3)), n):
        A = [sum(r[0] == i for r in votes) for i in range(3)]
        B = [sum(i in r[:2] for r in votes) for i in range(3)]
        x = pick(A,B)
        branches[tuple(sorted(A, reverse=True)), A[x] < max(A)] += 1
        for y in range(3):
            K = 4*A[x] - 3*A[y]
            J = 3*B[y] - 4*B[x]
            assert K >= 0 and (J <= 0 or J**2 <= 12*K), (A,B,x,y)
        nprofiles += 1
    assert nprofiles == 2002
    print('9 x 3, verified unordered anonymous profiles:', nprofiles)
    print('Cases choosing fewer than four firsts despite a four-vote plurality:', branches[(4,3,2),True])
    votes = [(0,1,2)]*4 + [(1,2,0)]*3 + [(2,1,0)]*2
    p = Fraction(3,5)
    total = [0]*3
    # Reconstruct expected utilities from all three-bit draws under Bernoulli(p).
    for pattern in range(8):
        h = bin(pattern).count('1')
        prob = p**h*(1-p)**(3-h)
        for r in votes:
            for i in r[:h]:
                total[i] += prob
    print('Welfare at p = 3/5:', [str(t) for t in total])
    assert total[0]/total[1]==Fraction(67,93)<Fraction(3,4)
    # Coefficients of the first-order term as p tends to zero.
    leading = [3*sum(r[0]==i for r in votes) for i in range(3)]
    assert leading == [12,9,6]
    print('Ratio of plurality to best:', total[0]/max(total))
    print('Ratios in the sparse limit:', [str(Fraction(t,max(leading))) for t in leading])

if __name__=='__main__':
    main()
