"""Exact budget check on the two-node matrix of equation (20)."""
from fractions import Fraction as Q

def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, column))
             for column in zip(*b)] for row in a]

def eligible(matrix):
    n = len(matrix)
    return all(abs(x-Q(1, n)) <= Q(1, 1024*n) for row in matrix for x in row)

if __name__ == "__main__":
    w = [[Q(19, 20), Q(1, 20)], [Q(1, 20), Q(19, 20)]]
    m = w
    for q in range(1, 68):
        assert eligible(m) == (Q(9, 10)**q <= Q(1, 1024))
        if eligible(m):
            break
        m = multiply(m, w)
    assert q == 66 and eligible(m)
    print("First budget meeting the sufficient entrywise criterion:", q)
