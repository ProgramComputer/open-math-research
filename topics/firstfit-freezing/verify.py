"""Small exhaustive tests for bipartite matching over time. Python 3.10+."""
from functools import cache
from itertools import combinations, permutations, product


def paths(rows, old, new, time):
    """List all simple augmenting paths as slot sequences in the timed problem."""
    found = []

    def visit(choices, used):
        for s in choices:
            if s <= time or s in used:
                continue
            extended = used + (s,)
            if s in old:
                visit(rows[old.index(s)], extended)
            else:
                found.append(extended)

    visit(new, ())
    return sorted(found)


def shrink(rows, old, time):
    """Keep expired jobs as forced singletons and discard expired movable options."""
    return tuple((s,) if s <= time else tuple(q for q in row if q > time)
                 for row, s in zip(rows, old))


def hamming(slots, rows, old, new, time):
    """Directly enumerate injections and enforce the time condition on old jobs."""
    costs = []
    for result in permutations(slots, len(old) + 1):
        if result[-1] not in new:
            continue
        if all(q in row and (q == s or min(q, s) > time)
               for row, s, q in zip(rows, old, result)):
            costs.append(sum(s != q for s, q in zip(old, result)))
    return min(costs, default=None)


@cache
def potentials(rows):
    scores = [0] * 4
    for r in range(1, len(rows) + 1):
        for sub in combinations(rows, r):
            size = len(set().union(*sub))
            for k in range(1, 5):
                scores[k-1] = max(scores[k-1], (k+1)*r - k*size)
    assert max(scores) <= len(rows)
    return scores


def subsets(slots):
    return [choice for r in range(len(slots) + 1) for choice in combinations(slots, r)]


def check_local(slots):
    checked = accepted = long_paths = 0
    choices = subsets(slots)
    # Relabel the old jobs by increasing order of their occupied slot.
    for old in choices:
        options = [[row for row in choices if s in row] for s in old]
        for rows in product(*options):
            original = potentials(rows)
            for time in range(len(slots)+1):
                frozen = shrink(rows, old, time)
                before = potentials(frozen)
                assert all(x <= y for x, y in zip(original, before))
                for new in choices:
                    if any(t <= time for t in new):
                        continue
                    checked += 1
                    legal = paths(rows, old, new, time)
                    assert legal == paths(frozen, old, new, 0)
                    cost = min((len(p)-1 for p in legal), default=None)
                    assert cost == hamming(slots, rows, old, new, time)
                    if cost is None:
                        continue
                    accepted += 1
                    after = potentials(frozen + (new,))
                    L = len(old).bit_length()  # ceil(log2(number of jobs after admission))
                    for k, (x, y) in enumerate(zip(before, after), 1):
                        assert x <= y
                        if cost > k*L:
                            long_paths += 1
                            assert y >= x + k + 1
    return checked, accepted, long_paths


def check_runs(slots, horizon):
    # Every sequence of nonempty feasible sets, all nondecreasing arrival times
    # and all shortest-path ties. Merge only identical states, keeping the
    # greatest total cost to detect any violation.
    choices = subsets(slots)[1:]
    states = {(0, (), ()): 0}
    worst = []
    for _ in range(horizon):
        nxt = {}
        for (last, rows, old), cost in states.items():
            for time in range(last, len(slots)):
                for new in choices:
                    if min(new) <= time:
                        continue
                    legal = paths(rows, old, new, time)
                    if not legal:
                        key = time, rows, old
                        nxt[key] = max(cost, nxt.get(key, 0))
                        continue
                    length = min(map(len, legal))
                    for path in legal:
                        if len(path) != length:
                            continue
                        m = len(old) + 1
                        L = (m-1).bit_length()
                        total = cost + length - 1
                        assert total <= m*L*(L+1)
                        move = dict(zip(path, path[1:]))
                        assigned = tuple(move.get(s, s) for s in old) + (path[0],)
                        key = time, rows + (new,), assigned
                        nxt[key] = max(total, nxt.get(key, 0))
        states = nxt
        worst.append(max(states.values()))
    return worst


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    first = ((1, 2, 3, 4, 5), (1, 2, 3), (3, 4), (4, 5))
    assert [hamming((1, 2, 3, 4, 5), first, (1, 2, 3, 4), (2,), t)
            for t in (0, 1)] == [2, 3]
    slots = (1, 2, 3, 4)
    print('Local cases, feasible extensions and long-path charges:', check_local(slots))
    print('Maximum total over arrival counts 1 through 4:', check_runs(slots, 4))
    print('PASS')
