"""Audit the five graph examples independently of the proof authors' code.
Python 3.10+ with assertions. Each native word gives two heads, then a tip.
"""
from itertools import combinations


def names(text):
    return {frozenset(w) for w in text.split()}


def edges(t):
    return {frozenset(e) for e in combinations(t, 2)}


def all_triangles(E):
    return {e | {c} for e in E for c in set().union(*E) - e if
            all(frozenset((c, d)) in E for d in e)}


def feasible(chosen, triangles):
    return chosen <= triangles and len(set().union(*(edges(t) for t in chosen))) == 3 * len(chosen)


def rank(triangles, seed):
    """Maximum clique in the graph of pairs of compatible triangles.

    Choose a greedy partition into independent sets. In every prefix of the
    resulting order, the clique size is at most the number of sets used so far.
    Explore each possible last vertex of a larger clique in reverse order.
    """
    assert feasible(seed, triangles)
    best = len(seed)
    triangles = sorted(triangles, key=lambda t: sorted(t))
    adj = [sum(1 << i for i, s in enumerate(triangles) if len(t & s) <= 1)
           for t in triangles]

    def visit(count, eligible):
        nonlocal best
        best = max(best, count)
        if count + eligible.bit_count() <= best:
            return
        remaining = eligible
        order = []
        color = 0
        while remaining:
            color += 1
            possible = remaining
            while possible:
                v = possible & -possible
                order.append((v, color))
                possible &= ~v & ~adj[v.bit_length() - 1]
                remaining ^= v
        for v, bound in reversed(order):
            if count + bound <= best:
                return
            eligible ^= v
            visit(count + 1, eligible & adj[v.bit_length() - 1])

    visit(0, (1 << len(triangles)) - 1)
    return best


def audit(tag, native, rows, ordinary, matching, extra, designations, expected,
          payments=None, change=None, drop_label=''):
    owners = names(native)
    q = len(owners)
    H = set(''.join(w[:2] for w in native.split()))
    R = set(rows)
    C = H - R
    assert R <= H and all(len(t & H) == 2 for t in owners)
    legs = set().union(*(edges(t) for t in owners))
    bases = {t & H for t in owners}
    assert len(legs) == 3*q and len(bases) == q and not all_triangles(bases)
    M = names(matching)
    assert len(set().union(*M)) == 2*len(M) and not H & set().union(*M)
    F = legs | M | names(ordinary) | names(extra)
    X = {frozenset((h, 'x')) for h in H}
    assert 'x' not in set().union(*F)
    T, T0, K = [all_triangles(E) for E in (F, F - M, F - M | X)]
    ranks = [rank(U, owners) for U in (T, T0, K)]
    assert ranks == expected
    A = {t for t in T - owners if len(t & H) == 2}
    ordinary_contacts = {t for t in T if len(t & H) == 1 and t-H not in M}
    assert all(t & R for t in ordinary_contacts)
    W = names(designations)
    assert W <= T and {t-H for t in W} == M and len(W) == len(M)
    assert all(len(t & C) == 1 and len(t & H) == 1 for t in W)
    blocked = {t for t in owners if any(len(t & w) == 2 for w in W)}
    row_edges = {t for t in ordinary_contacts if
                 all(any((t & H) | {L} <= b for b in blocked) for L in t-H)}
    roots = {t for t in blocked if any(len(t & c) == 2 for c in row_edges)}
    isolates = {t for t in blocked - roots if t & R}
    assert len({t-H for t in blocked}) == len(blocked)
    report = [tag, 'q', q, 'ranks', *ranks, 'w,h,roots', len(W), len(blocked), len(roots)]
    if tag in ('tip', 'short'):
        # Determine the words for the relevant row-a paths from incident owners.
        def word(alternates):
            seq = []
            for t in alternates:
                assert frozenset(t) in A
                incident = [b for b in owners if set(t[1:]) <= b]
                seq.append(next(iter(incident[0] - set(t))) if incident else '-')
            return ''.join(seq)
        if tag == 'tip':
            assert names('afP agQ') <= isolates and names('abR ahS') <= roots
            assert word(['abP', 'afQ', 'agX']) == 't-t'
        else:
            assert word(['abP', 'afX']) == 'tt'
            augmented = (owners - names('abR ahS afP tbP tfX')) | names('aRS xah abP afX tfP xtb')
            assert feasible(augmented, K) and len(augmented) == q+1
            print(*report, 'augment', len(augmented))
            return
    else:
        assert ordinary_contacts == row_edges
        baseline = (owners - blocked) | W | row_edges
        assert feasible(baseline, T)
        report += ['baseline', len(baseline)]
        if tag == 'cycle':
            assert A == names('dbT dbV dbW ecT fkT epV fqV ebV fbT')
            assert names('fgT ejV dlW') == isolates
        else:
            assert A == names('dbT egT' + (' fqT' if tag == 'change' else ''))
            assert {t for t in T if t-H == set('TU')} == names(
                'bTU gTU' + (' zTU' if tag == 'change' else ''))
        if change:
            new = (baseline - names(change[0])) | names(change[1])
            assert feasible(new, T) and len(new) == change[2]
            report += ['updated', len(new)]

    buy = (bases - {t & H for t in roots}) | (M - names(drop_label))
    buy |= {t - C for t in roots} | names(payments[0])
    assert len(buy) == payments[1] and buy <= F|X
    assert all(edges(t) & buy for t in all_triangles(F|X))
    print(*report, 'cover', len(buy))


if __name__ == '__main__':
    assert __debug__
    cycles = 'abR ahS aiT ajU akV dbA dhB diC djD dkE '
    labels = 'RS ST TU UV VR AB BC CD DE EA'
    doubles = 'RA SB TC UD VE '
    choices = 'bRA hSB iTC jUD kVE '
    audit('tip', cycles+'afP agQ tbP tgX flJ gmK', 'adt', labels,
          doubles+'PJ QK', 'fQ aX', choices+'fPJ gQK', [16]*3, ('ax dx bP tX', 27))
    audit('short', cycles+'afP tbP tfX agQ tiQ tgY dnL thL tnZ dpM tjM tpW', 'adt',
          labels, doubles+'PF QG LN MO', 'fF gG nN pO aX aY dZ dW',
          choices+'fPF gQG nLN pMO', [22,22,23])
    first = 'dbR dhS egC ekK dgT ebT brA hsB gvD kwE'
    match = 'RA SB CD KE TU'
    selected = 'bRA hSB gCD kKE gTU'
    audit('return', first, 'de', 'RS CK', match, 'gU bU', selected, [10]*3,
          ('dx ex gT bT', 18), drop_label='TU')
    audit('change', first+' fqP fiQ qtL iwM fzT', 'def', 'RS CK PQ', match+' PL QM',
          'gU bU zU qT', selected+' qPL iQM', [15]*3, ('dx ex fx dT eT fT', 28),
          ('gTU fzT', 'zTU dgT fqT', 13))
    audit('cycle', 'dbR dhS epA ecC fkB fqD fgT dkT ebT ejV dpV fbV dlW brI hsJ ptK cuL kvM qwN',
          'def', 'RS AC BD', 'RI SJ AK CL BM DN TO VP WQ', 'cT qV bW gO jP lQ',
          'bRI hSJ pAK cCL kBM qDN gTO jVP lWQ', [19]*3,
          ('dx ex fx fT dT eT eV dV fV dW', 38),
          ('ebT fbV', 'fbT ecT ebV fqV dbW', 19))
