"""Direct checks of the link reductions. Python 3.9+, no packages."""
from collections import Counter
from itertools import combinations, product


def pairs(vertices):
    return set(combinations(sorted(vertices), 2))


def edges(text):
    return {tuple(sorted(e)) for e in text.split()}


def faces(E):
    vertices = sorted({v for e in E for v in e})
    return [pairs(t) for t in combinations(vertices, 3) if pairs(t) <= E]


def witness(graph, packing, cover=None):
    used = set()
    for face in packing.split():
        T = pairs(face)
        assert len(T) == 3 and T <= graph and not T & used, face
        used |= T
    if cover:
        C = edges(cover)
        assert C <= graph and all(C & T for T in faces(graph))


def local():
    # Triangle link. In the unavoidable-edge case display only the pages
    # used in an augmentation, or all pages of the deleted edge for a cover.
    for u in ['acpi', 'acpij']:
        U, Q = pairs(u), pairs('yabc')
        first = 'api' if len(u) == 4 else 'apj cij'
        witness(U | Q | edges('bp at bt'), f'yac abt bcp {first}')
        covU = 'ac ip' if len(u) == 4 else 'ac ci ai jp'
        witness(U | Q | edges('bp'), first, f'bp yb {covU}')
        for v in ['bcpk', 'bcpkl']:
            D = pairs(v)
            second = 'bck' if len(v) == 4 else 'bck pkl'
            attached = 'cpi' if len(u) == 4 else 'cpi aij'
            witness(U | Q | D, f'yac abp {attached} {second}')
    wheel = edges('ac bc bp pq aq ad bd cd pd qd')
    witness(wheel | pairs('yabc'), 'acd bpd', 'ac bd qd yb')
    witness(wheel | pairs('yabc') | edges('at bt'), 'abt yac bcd pqd')

    # Four-clique link. The last two faces use the same shared-edge convention.
    Q = pairs('yabcd')
    witness(Q, 'yab ycd', 'ac ab bc yd')
    witness(Q | pairs('acpi') | pairs('bcpk'), 'cpi bck yac ybd abp')

    # All choices of the exposed edges among the six edges of the link.
    M = edges('ab cd')
    L = pairs('abcd')
    cases = Counter()
    for r in range(7):
        for exposed in combinations(L, r):
            S = set(exposed)
            # Exposures in Q cannot be contained in a four-cycle.
            if any(not S & match for match in
                   (M, edges('ac bd'), edges('ad bc'))):
                continue
            retained = S - M
            assert any(set(e) & set(f) for e, f in combinations(retained, 2))
            cases['exposure patterns'] += 1
    # Paw and diamond links. Test lost faces directly for each payment.
    for E, pay in [(edges('ab ac bc ad'), 'bc ad ya'),
                   (L - edges('cd'), 'ac bd ya yb'),
                   (L - edges('cd'), 'ac bd ad yb'),
                   (L - edges('cd'), 'ac ab ya yb'),
                   (L - edges('cd'), 'ac ad yb')]:
        graph = E | edges('ya yb yc yd')
        witness(graph, 'ybc yad' if len(E) == 4 else 'yac ybd', pay)
    # In the diamond both possible matchings must pass the path-end test.
    for flags in product((0, 1), repeat=4):
        ac, ad, bc, bd = flags
        if bc + ad <= 1 and ac + bd <= 1 and ac + bc and ad + bd:
            assert (ac == ad) and (bc == bd) and ac != bc
            cases['diamond patterns'] += 1
    print('Local witnesses passed', dict(cases))


def extend(n, M):
    """All triangle-free supersets of a prescribed matching M."""
    candidates = sorted(pairs(range(n)) - M)
    E = M.copy()
    adj = [set() for _ in range(n)]
    for u, v in M:
        adj[u].add(v)
        adj[v].add(u)

    def grow(i):
        if i == len(candidates):
            yield E.copy()
            return
        yield from grow(i + 1)
        u, v = candidates[i]
        if not adj[u] & adj[v]:
            adj[u].add(v)
            adj[v].add(u)
            E.add((u, v))
            yield from grow(i + 1)
            E.remove((u, v))
            adj[u].remove(v)
            adj[v].remove(u)
    return grow(0)


def color(n, E):
    adj = [set() for _ in range(n)]
    for u, v in E:
        adj[u].add(v)
        adj[v].add(u)
    components, side, bipartite = 0, {}, True
    for v in range(n):
        if v in side:
            continue
        components += 1
        side[v] = 0
        todo = [v]
        while todo:
            u = todo.pop()
            for w in adj[u]:
                if w not in side:
                    side[w] = 1 - side[u]
                    todo.append(w)
                elif side[w] == side[u]:
                    bipartite = False
    return components, bipartite


def covers(n, E, k):
    return [set(C) for C in combinations(range(n), k)
            if not (E & pairs(set(range(n)) - set(C)))]


def second_matching():
    """Witness showing that the second matching can fail König equality."""
    M = edges('01 23 45 67')
    N = edges('17 25 34 68')
    J = M | N | edges('28 37 48 56')
    assert not faces(J)
    for F in [M, N]:
        assert len({v for e in F for v in e}) == 8
    # K is bipartite after ignoring vertex 0. Each side is a minimum
    # cover, and together they touch every member of M.
    for X in ('1358', '2467'):
        assert all(len(set(e) & set(X)) == 1 for e in J - M)
    assert all(set(e) & set('13582467') for e in M)
    V = set('012345678')
    assert not any(not (pairs(T) & (J-N)) for T in combinations(V, 5))
    assert not (pairs('0246') & (J-N))


def check_matching():
    counts = Counter()
    # Relabel the prescribed maximum matching as (0,1), (2,3), ...
    for n in range(4, 8):
        for m in range(2, n // 2 + 1):
            M = {(2*i, 2*i+1) for i in range(m)}
            for J in extend(n, M):
                components, bipartite = color(n, J)
                if components > 1 or (2*m + 2 <= n and any(
                    len({v for e in T for v in e}) == 2*m + 2
                    for T in combinations(J, m+1))):
                    continue
                counts['connected inputs'] += 1
                if m >= 3:
                    assert covers(n, J, 2*m - 2)
                elif not bipartite:
                    assert n == len(J) == 5
                    counts['five-cycles'] += 1
                K = J - M
                if not color(n, K)[1] or covers(n, K, m-2):
                    continue
                candidates = covers(n, K, m-1)
                if not candidates:
                    C = covers(n, K, m)
                    assert C
                    if n == 2*m:
                        assert all(any(set(e) & c for c in C) for e in M)
                        counts['perfect with full second matching'] += 1
                    continue
                # Enumerate precisely the no-option sets allowed by the two
                # local tests. Check the saved cover for each choice of v.
                for C in candidates:
                    eligible = [e for e in M if set(e).isdisjoint(C)]
                    for k in range(1, len(eligible)+1):
                        for I in combinations(eligible, k):
                            Z = {v for e in I for v in e}
                            if any(set(e).isdisjoint(Z) for e in K):
                                continue
                            for v in C:
                                neighbors = {w for e in K if v in e for w in e if w != v}
                                assert neighbors <= Z
                                assert all(len(set(e) & neighbors) <= 1 for e in I)
                                for choice in product(*I):
                                    if not neighbors <= set(choice):
                                        continue
                                    S = (C - {v}) | set(choice)
                                    paid = M - set(I)
                                    assert len(S) + len(paid) == 2*m-2
                                    assert all(set(e) & S for e in J - paid)
                                    counts['saved covers'] += 1
                                    if not bipartite:
                                        counts['nonbipartite saved covers'] += 1
    print('Matching tests, orders 4 to 7', dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled. Run without -O.')
    local()
    second_matching()
    check_matching()
