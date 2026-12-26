"""Exact checks supplementing the parity argument. Standard Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product


def weight(i, j):
    if min(i, j) == 1:
        return F(1, max(i, j))
    return F(3 if max(i, j) == 3 else 4, 10)


def local():
    z = {1: F(1, 6), 2: F(1, 20), 3: F(0)}
    profiles, outcomes = 0, 0
    for i in range(1, 4):
        for j in range(i, 4):
            rows = {}
            for p in range(i):
                for a in range(min(i-p, 2)):
                    t = i+j-2-p-a
                    # Common tests are the first p, followed by a opposing tests.
                    # In the remaining coordinates the first side comes first.
                    for r in (0, 3, 4):
                        for support in combinations(range(t), r):
                            for rhs in range(2 if r else 1):
                                values = []
                                for x in product((0, 1), repeat=t):
                                    if sum(x[b] for b in support) % 2 != rhs:
                                        continue
                                    l = sum(x[:i-1])
                                    m = sum(x[:p]) + a - sum(x[p:p+a]) + sum(x[i-1:])
                                    values.append(weight(1+l, 1+m))
                                avg = sum(values) / len(values)
                                key = (p, a, r)
                                rows[key] = min(rows.get(key, 1), avg)
                                profiles += 1
                                outcomes += len(values)
            print((i, j), 'independent', min(y for (p,a,r),y in rows.items() if not r),
                  'one relation', min((y for (p,a,r),y in rows.items() if r), default='-'))
            assert min(rows.values()) >= F(23, 60) + z[i] + z[j]
    print('profiles', profiles, 'conditional tests', outcomes)
    for i in range(1, 4):
        coeff = F(1, 2) - F(i, 4) * (F(23, 120) + z[i])
        margin = F(8-i, 14) - coeff
        assert margin > 0
        print('degree', i, 'coefficient', coeff, 'margin', margin)
        if i == 2:
            assert 4*margin > F(1, 7)


def block():
    # The blue cycle runs in cyclic order around the four vertices.
    costs = [0, 0]
    for bits in product(range(2), repeat=4):
        missed = [i for i in range(4) if bits[i-1] == bits[(i+1)%4] != bits[i]]
        repair = (len(missed) + 1) // 2
        costs[sum(bits)%2] += repair
        assert len(missed) in (0, 1, 4)
    assert costs == [4, 8]
    print('expected repairs', 'even', F(costs[0], 8), 'unrestricted', F(sum(costs), 16))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the script without -O")
    block()
    local()
