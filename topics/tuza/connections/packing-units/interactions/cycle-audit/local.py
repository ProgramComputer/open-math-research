"""Small separation and abstract orientation tests. Python 3.10+, no -O."""
from itertools import combinations, product
import check


def separation():
    graph = frozenset().union(*(check.clique(frozenset('abcdxyz'.index(v) for v in word))
                                for word in ('abcx', 'abcy', 'dxz', 'dxc', 'dyc')))
    assert len(graph) == 14
    assert check.instance(7, graph) == (2, False, True)
    assert check.counts['accepted with triples'] == 2
    print('seven vertices, two maximum packings, both accepted only by the demand test')


def local():
    """Enumerate abstract demands, without assuming realizability by a maximum packing."""
    check.counts.clear()
    vs = list(map(frozenset, ('abx', 'bcy', 'caz')))
    owners = list(map(check.clique, vs))
    central = check.clique(frozenset('abc'))
    private = check.clique(frozenset('xyz'))
    d = frozenset().union(*owners)
    tips = list(map(frozenset, 'pqr'))
    pair_options = {}
    for i, j in combinations(range(3), 2):
        common = vs[i] & vs[j]
        choices = [check.clique(common | {x, y}) for x in vs[i] - common for y in vs[j] - common
                   if frozenset((x, y)) not in d]
        assert len(choices) == 3
        pair_options[i, j] = choices
    # Each owner has no pages, either one of two noncentral bases, or a common tip.
    types = [[frozenset(), *(frozenset([e]) for e in x - central), x] for x in owners]
    for bases in product(*types):
        pre = frozenset().union(*(b for b in bases if len(b) == 1))
        pages = [check.clique(e | tip) for b, tip in zip(bases, tips) for e in b]
        permitted = {}
        for ij, ts in pair_options.items():
            live = [t for t in ts if not t & pre]
            permitted[ij] = [s for r in range(len(live) + 1) for s in combinations(live, r)
                             if all(owners[i].intersection(*s) for i in ij if len(bases[i]) == 3)]
        for config in product(*permitted.values()):
            demands = [t for pair in config for t in pair]
            # All three unpaid private edges would form a residual triangle.
            if private <= frozenset().union(*demands):
                continue
            groups = dict(zip(permitted, config))
            groups[0, 1, 2] = [central]
            ts = owners + [central] + pages + demands
            assert check.build(ts, 3, owners, vs, bases, tips, groups, pre, True)
    assert check.counts['special type 3'] == 63
    for key in ('accepted with triples', 'accepted with marks', 'special type 2', 'special type 3'):
        print('abstract', key, check.counts[key])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    separation()
    local()
