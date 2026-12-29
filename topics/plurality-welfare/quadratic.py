"""Recreate the independent review's finite check on labelled ballots."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations

def matrices():
    steps = [tuple(int(t[i] == j) for i in range(3) for j in range(3))
             for t in permutations(range(3))]
    counts = Counter({(0,) * 9: 1})
    for _ in range(9):
        nxt = Counter()
        for v, count in counts.items():
            for step in steps:
                nxt[tuple(x+y for x,y in zip(v,step))] += count
        counts = nxt
    return counts

def winners(rows):
    for x,y,z in permutations(range(3)):
        if rows[x] >= rows[y] >= rows[z]:
            if (rows[x][0],rows[y][0],rows[z][0]) == (4,3,2) and rows[x][1] == 0:
                yield y
            else:
                yield x

def minimum(u,v):
    # Four times selected welfare minus three times rival, divided by p.
    a,b,c = (4*i-3*j for i,j in zip(u,v))
    A,B,C = a-2*b+c, 3*(b-a), 3*a
    candidates = [C, A+B+C]
    if A > 0 and 0 < -B < 2*A:
        candidates.append(C - Q(B*B,4*A))
    return min(candidates)

def main():
    counts = matrices()
    choices = checks = tight = 0
    for v in counts:
        rows = [v[i:i+3] for i in (0,3,6)]
        wins = set(winners(rows))
        assert wins
        choices += len(wins)
        for x in wins:
            for y in range(3):
                if y == x:
                    continue
                value = minimum(rows[x], rows[y])
                assert value >= 0
                tight += value == 0
                checks += 1
    stats = (sum(counts.values()), len(counts), choices, checks, tight)
    print("Labelled profiles, matrices, choices, comparisons, zero minima:", *stats)
    assert stats == (6**9, 1540, 1557, 3114, 30)

if __name__ == '__main__':
    main()
