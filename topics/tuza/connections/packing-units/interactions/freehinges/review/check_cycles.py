"""Finite stress tests of the two functional graphs in the no-leg argument.
All labels are abstract. No realizability by a graph is claimed.
"""
from collections import deque
from itertools import product

def settled(c, a, b):
    return (a | b | c) == 3 and (c or a == 3 or b == 3)

def opposite(m):
    assert m
    return 1 if m == 2 else 2

def strip(f):
    n = len(f)
    visits = [0]*n
    for j in f:
        if j >= 0:
            visits[j] += 1
    q = deque(i for i, d in enumerate(visits) if not d)
    order = []
    while q:
        i = q.popleft()
        order.append(i)
        j = f[i]
        if j >= 0:
            visits[j] -= 1
            if not visits[j]:
                q.append(j)
    cycles = []
    for i in range(n):
        if visits[i]:
            c = []
            while visits[i]:
                c.append(i)
                visits[i] -= 1
                i = f[i]
            assert i == c[0]
            cycles.append(c)
    return order, cycles


def ordinary(f, order, cycles, option):
    # Each terminal has a leg paid in one cover outside this accounting.
    n = len(f)
    external = [i%3+1 for i in range(n)]
    paid = [0]*n
    conn = [0]*n
    available = set(range(n))
    def pair(i):
        j = f[i]
        if paid[i] == 3 or (paid[j] if j >= 0 else external[i]) == 3:
            return
        available.remove(i)
        if j >= 0:
            available.remove(j)
            paid[j] |= 3
        else:
            conn[i] |= opposite(external[i])
    for i in order:
        pair(i)
    for cycle in cycles:
        m = len(cycle)
        cut = next((j for j, i in enumerate(cycle) if paid[i] == 3), None)
        if cut is not None:
            for i in cycle[cut+1:] + cycle[:cut]:
                pair(i)
            continue
        for i in cycle:
            available.remove(i)
        if m%2:
            i = cycle[0]
            # options 0 and 4 denote the two kinds of new reserve purchase.
            if option in (0,4):
                conn[i] = 1
                paid[i] = 2
                assert settled(paid[i], 1, 0)
                if option == 4:
                    prior_yz, new_yv = 3, 3
                    assert all(settled(e, 0, 0) for e in (prior_yz,new_yv))
                    assert new_yv.bit_count() + conn[i].bit_count() == 3
                else:
                    assert conn[i].bit_count() + 1 == 2
            else:
                conn[i] = option
                paid[i] = opposite(option)
            for u in cycle[2::2]:
                paid[u] = 3
        else:
            for u in cycle[1::2]:
                paid[u] = 3
        assert sum(paid[u].bit_count() for u in cycle) == m
    assert all(settled(conn[i],paid[i],paid[j] if j>=0 else external[i]) for i,j in enumerate(f))
    assert sum(m.bit_count() for m in paid) + sum(j<0 and conn[i].bit_count() for i,j in enumerate(f)) == n-len(available)


def groups(word):
    # Label first connectors by connected components of the specified
    # equality graph (each index with j=1 joins the previous index).
    k = len(word)
    label = list(range(k))
    for i, j in enumerate(word):
        if j == 1:
            a, b = label[i-1], label[i]
            label = [a if x == b else x for x in label]
    first = {(x, s) for x in label for s in (0, 1)}
    cost = len(first)
    for i, j in enumerate(word):
        # The j-th connector of this group is the first of its predecessor.
        assert (label[i-1], 0) in first and (label[i-1], 1) in first
        assert j != 1 or label[i-1] == label[i]
        for t in (2,3):
            if t == j:
                continue
            cost += 1
            for m in (1,2,3):
                assert settled(opposite(m), m, 0)
    assert cost <= 3*k


if __name__ == '__main__':
    assert __debug__
    structures = passes = 0
    for n in range(1,7):
        for f in product(*(tuple(j for j in range(-1,n) if j != i) for i in range(n))):
            order, cycles = strip(f)
            if any(len(c)<4 for c in cycles):
                continue
            structures += 1
            for option in (range(5) if any(len(c)%2 for c in cycles) else (1,)):
                ordinary(f, order, cycles, option)
                passes += 1
    print('ordinary functional graphs through order 6', structures, 'runs', passes)
    count = 0
    for n in range(2,11):
        for word in product((1,2,3),repeat=n):
            groups(word)
            count += 1
    print('group cycles of lengths 2 through 10', count)
