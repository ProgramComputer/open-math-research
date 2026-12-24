"""Finite checks on the excess table and the switched-root digraph calculation."""
from fractions import Fraction as F
from itertools import product

def cost(total):
    return F((None, 2, 0, 3)[total], 2)

def check_table():
    excess = {(0, 1):2, (0, 2):0, (0, 3):3, (1, 1):0, (1, 2):F(1, 2)}
    for (ports, fixed), target in excess.items():
        for selected in range(ports + 1):
            assert cost(fixed + selected) + cost(fixed + ports - selected) - ports == target
    for selected in range(3):
        assert cost(1 + selected) + cost(3 - selected) == (0 if selected == 1 else F(5, 2))
    for ports in range(3):
        for initial in range(1, 4 - ports):
            for m in range(1, 4 - ports - initial):
                e = [excess[ports, initial + sum(bits)] for bits in product(range(2), repeat=m)]
                assert F(sum(e), len(e)) >= F(m, 4)
                assert (F(sum(e), len(e)) if ports == 0 else excess[ports, initial + m]) >= F(m, 2)
    print('Unpaired excess table and expected costs agree.')

def check_digraph(n):
    # j=n denotes a sink. Extend the assignment by X[n]=0.
    assignments = [xs+(0,) for xs in product(range(2), repeat=n)]
    count, worst = 0, 3*n
    for targets in product(*([j for j in range(n+1) if i != j] for i in range(n))):
        best = max(sum((0,2,3)[xs[i]-xs[j]] for i,j in enumerate(targets)) for xs in assignments)
        worst = min(worst, best)
        assert 3*best >= 5*n
        count += 1
    print(n, 'vertices,', count, 'maps, smallest maximum excess', worst)
if __name__ == '__main__':
    check_table()
    for n in range(1,7):
        check_digraph(n)
